module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Projective elimination over the complex numbers. The separating minors
are constructed in the coefficient ring, before specialization. -/

public section
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace CriticalFeedback.Elimination
variable {κ ι : Type}

theorem zero_component (p : MvPolynomial κ ℂ) (x : κ → ℂ)
    (h : ∀ t : ℂ, eval (t • x) p = 0) (n : ℕ) :
    eval x (homogeneousComponent n p) = 0 := by
  by_cases hn : p.totalDegree < n
  · rw [homogeneousComponent_eq_zero _ _ hn, map_zero]
  let f := fun i => Polynomial.C (eval x (homogeneousComponent i p)) *
    (Polynomial.X : Polynomial ℂ) ^ i
  have e : ∑ i ∈ Finset.range (p.totalDegree+1), f i = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h t]
    conv_rhs => rw [
      ← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, (homogeneousComponent_isHomogeneous i p).eval_smul, mul_comm]
  have z := congrArg (fun q : Polynomial ℂ => q.coeff n) e
  simpa [Polynomial.finsetSum_coeff, f, Polynomial.coeff_C_mul_X_pow,
    Nat.lt_succ_of_le (le_of_not_gt hn)] using z

abbrev Mon (κ : Type) (n : ℕ) := {d : κ →₀ ℕ // d.degree = n}

instance [Finite κ] (n : ℕ) : Fintype (Mon κ n) :=
  (Finsupp.finite_of_degree_eq (σ := κ) n).fintype

variable [Finite κ]

theorem eval_degree (p : MvPolynomial κ ℂ) (x : κ → ℂ) (n : ℕ) :
    eval x (homogeneousComponent n p) =
      ∑ d : Mon κ n, p.coeff d.val * eval x (monomial d.val 1) := by
  rw [eval_eq, support_homogeneousComponent]
  simp_rw [coeff_homogeneousComponent, eval_monomial, one_mul]
  let f := fun d : κ →₀ ℕ => p.coeff d * d.prod fun i e => x i ^ e
  trans ∑ d ∈ p.support with d.degree = n, f d
  · apply Finset.sum_congr rfl
    intro d hd
    simp only [(Finset.mem_filter.mp hd).2, ↓reduceIte]
    rfl
  rw [← Finset.sum_subtype_eq_sum_filter]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro d _ hd
  have : d.val ∉ p.support := by simpa using hd
  have he : p.coeff d.val = 0 := by simpa [mem_support_iff] using this
  simp [f, he]

abbrev Family (ι κ : Type) := MvPolynomial κ (MvPolynomial ι ℂ)

@[expose] def spec (s : ι → ℂ) : Family ι κ →+* MvPolynomial κ ℂ := map (eval s)

omit [Finite κ] in
theorem spec_surjective (s : ι → ℂ) : Function.Surjective (spec (κ := κ) s) :=
  map_surjective _ (fun c => ⟨C c, eval_C _⟩)

@[expose] def Fiber (I : Ideal (Family ι κ)) (s : ι → ℂ) (x : κ → ℂ) : Prop :=
  ∀ p ∈ I, eval x (spec s p) = 0

theorem monomial_lift (I : Ideal (Family ι κ)) (s : ι → ℂ)
    (h : ∀ x, Fiber I s x → x = 0) :
    ∃ n, ∀ d : Mon κ n, ∃ p ∈ I, spec s p = monomial d.val 1 := by
  let J := Ideal.map (spec s) I
  have hrad : Ideal.span (Set.range (X : κ → MvPolynomial κ ℂ)) ≤ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have he : Fiber I s x := fun p hp => by
      simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem (spec s) hp)
    simp [h x he]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨n, fun d => (Ideal.mem_map_iff_of_surjective _ (spec_surjective s)).mp
    (hn ((Ideal.mem_span_pow_iff_exists_isHomogeneous X _).mpr ?_))⟩
  refine ⟨map C (monomial d.val (1 : ℂ)), (isHomogeneous_monomial 1 d.property).map _, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A conical family has projectively closed image. For each parameter outside
the image, lift a full set of monomials and take the determinant of their
coefficients in that degree. -/
theorem separate (I : Ideal (Family ι κ))
    (hc : ∀ s x, Fiber I s x → ∀ t : ℂ, Fiber I s (t • x))
    (s : ι → ℂ) (h : ∀ x, Fiber I s x → x = 0) :
    ∃ D : MvPolynomial ι ℂ, eval s D ≠ 0 ∧
      ∀ u x, Fiber I u x → x ≠ 0 → eval u D = 0 := by
  obtain ⟨n, hl⟩ := monomial_lift I s h
  choose P hp he using hl
  let A : Matrix (Mon κ n) (Mon κ n) (MvPolynomial ι ℂ) :=
    Matrix.of fun i j => (P i).coeff j.val
  have calcA (u : ι → ℂ) (i j : Mon κ n) :
      (eval u).mapMatrix A i j = (spec u (P i)).coeff j.val := by
    rw [spec, coeff_map]
    rfl
  refine ⟨A.det, ?_, ?_⟩
  · have hid : (eval s).mapMatrix A = 1 := by
      ext i j
      simp only [calcA, he, coeff_monomial, Matrix.one_apply, Subtype.val_inj]
    rw [RingHom.map_det, hid, det_one]
    exact one_ne_zero
  intro u x hx hne
  rw [RingHom.map_det]
  let v : Mon κ n → ℂ := fun d => eval x (monomial d.val 1)
  have hv : (eval u).mapMatrix A *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, calcA, v, Pi.zero_apply, ← eval_degree]
    exact zero_component _ _ (fun t => hc u x hx t _ (hp i)) _
  by_contra hdet
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have e := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv)
    (⟨Finsupp.single i n, Finsupp.degree_single i n⟩ : Mon κ n)
  change x i ≠ 0 at hi
  change eval x (monomial (Finsupp.single i n) 1) = 0 at e
  rw [← X_pow_eq_monomial, map_pow, eval_X] at e
  exact pow_ne_zero n hi e

omit [Finite κ] in
theorem fiber_span {α : Type} (E : α → Family ι κ) (s : ι → ℂ) (x : κ → ℂ) :
    Fiber (Ideal.span (Set.range E)) s x ↔ ∀ i, eval x (spec s (E i)) = 0 := by
  refine ⟨fun h i => h _ (Ideal.subset_span (Set.mem_range_self _)), fun h => ?_⟩
  have hin : Ideal.span (Set.range E) ≤ RingHom.ker ((eval x).comp (spec s)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact fun _ hp => hin hp

end CriticalFeedback.Elimination
