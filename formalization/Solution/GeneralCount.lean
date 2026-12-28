module

public import Solution.CompactBranches
public import Mathlib.Analysis.Normed.Module.Connected

/-! Constancy of the number of simple complex intersections. -/

public section
noncomputable section
open Filter Topology
open scoped Classical

namespace CriticalFeedback.Degree

variable {m N k : ℕ}

theorem continuous_curry_forms {K : Type} [TopologicalSpace K] :
    Continuous (Function.curry : (FormIndex m N k → K) → Forms K m N k) :=
  continuous_pi fun i => continuous_pi fun L => continuous_apply (i,L)

theorem dense_forms {D : MvPolynomial (FormIndex m N k) ℂ} (hD : D ≠ 0) :
    Dense {H : Forms ℂ m N k | MvPolynomial.eval (FormCoord H) D ≠ 0} := by
  have hs : Function.Surjective (Function.curry :
      (FormIndex m N k → ℂ) → Forms ℂ m N k) := fun H => ⟨FormCoord H,rfl⟩
  apply (hs.denseRange.dense_image continuous_curry_forms (complex_nonzero hD)).mono
  rintro H ⟨x,hx,rfl⟩
  exact hx

theorem General.exists_form {P : Forms ℂ m N k → Prop} (h : General P) : ∃ H, P H := by
  obtain ⟨D,hD,h⟩ := h
  obtain ⟨H,hh⟩ := (dense_forms hD).nonempty
  exact ⟨H,h _ hh⟩

theorem eval_on_line {ι : Type} (p : MvPolynomial ι ℂ) (a b : ι → ℂ) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ, q.eval z =
      MvPolynomial.eval (fun i => a i + z * b i) p := by
  let f := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))
  refine ⟨f p,fun z => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => simp [f]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,map_mul]; simp [f]; exact Or.inl (mul_comm _ _)

theorem constant_principal_open {α : Type} (D : MvPolynomial (FormIndex m N k) ℂ)
    (c : Forms ℂ m N k → α)
    (h : ∀ H, MvPolynomial.eval (FormCoord H) D ≠ 0 → ∀ᶠ K in 𝓝 H, c K = c H)
    {H K : Forms ℂ m N k} (hh : MvPolynomial.eval (FormCoord H) D ≠ 0)
    (hk : MvPolynomial.eval (FormCoord K) D ≠ 0) : c H = c K := by
  let L := fun t : ℂ => H + t • (K-H)
  have lc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : L 0 = H := by simp [L]
  have h1 : L 1 = K := by simp [L]
  obtain ⟨q,hq⟩ := eval_on_line D (FormCoord H) (FormCoord (K-H))
  change ∀ t, q.eval t = MvPolynomial.eval (FormCoord (L t)) D at hq
  have hn : q.eval 0 ≠ 0 := by rw [hq,h0]; exact hh
  have hn' : q.eval 1 ≠ 0 := by rw [hq,h1]; exact hk
  let U := {t | q.IsRoot t}ᶜ
  have hc : IsPathConnected U :=
    (Polynomial.finite_setOfPred_isRoot (p := q) (by rintro rfl; simp at hn)).countable
      |>.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc.isConnected.isPreconnected
  have hl : IsLocallyConstant (fun z : U => c (L z.val)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hu : MvPolynomial.eval (FormCoord (L z.val)) D ≠ 0 := by rw [← hq]; exact z.property
    exact (lc.comp continuous_subtype_val).continuousAt.tendsto.eventually (h _ hu)
  have he := hl.apply_eq_of_preconnectedSpace ⟨0,hn⟩ ⟨1,hn'⟩
  simpa only [h0,h1] using he

theorem general_of_regular {I : Pivot m N} (hw : weight I = k) {H : Forms ℂ m N k}
    (hr : RegularSections I H) {n : ℕ} (hc : (schubertSections I H).ncard = n) :
    General (fun K : Forms ℂ m N k => (schubertSections I K).Finite ∧
      (schubertSections I K).ncard = n ∧ simpleSection I K) := by
  obtain ⟨D,hd,he⟩ := general_simple I hw
  obtain ⟨G,hg,hf,hc'⟩ := (dense_forms hd).inter_nhds_nonempty (regular_count hr).2
  have heq : ∀ K : Forms ℂ m N k, MvPolynomial.eval (FormCoord K) D ≠ 0 →
      ∀ᶠ K' in 𝓝 K, (schubertSections I K').ncard = (schubertSections I K).ncard :=
    fun K hk => (regular_count (regular_of_simple (he K hk))).2.mono fun _ hh => hh.2
  refine ⟨D,hd,fun K hk => ⟨(regular_count (regular_of_simple (he K hk))).1,?_,he K hk⟩⟩
  exact (constant_principal_open D (fun F => (schubertSections I F).ncard) heq hk
    (H := K) (K := G) hg).trans (hc'.trans hc)

end CriticalFeedback.Degree
