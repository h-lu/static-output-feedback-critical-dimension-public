module

public import Solution.Positive
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Independent parameters for realification

We use algebraic derivations on the scalar field in the incidence count.
A real transcendence basis provides parameters whose complex coordinates
and conjugate coordinates can be differentiated independently. No
continuity of these derivations is asserted or needed.
-/

public section
noncomputable section
open TrivSqZeroExt
open scoped IntermediateField.algebraAdjoinAdjoin ComplexConjugate

namespace CriticalFeedback.Pencil

abbrev Diff := Derivation ℤ ℂ ℂ
abbrev DualC := TrivSqZeroExt ℂ ℂ

theorem independent_reals (ι : Type) [Countable ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have : Infinite s := by
    by_contra! hfin
    let K := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
    have : Algebra.IsAlgebraic K ℝ := hs.isAlgebraic
    have : Countable (MvPolynomial s ℚ) := Cardinal.mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans <| max_le (max_le
        (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
        (Cardinal.mk_le_aleph0_iff.mpr inferInstance)) le_rfl)
    have : Countable K := Countable.of_equiv _ hs.1.aevalEquiv.toEquiv
    have h := Algebra.IsAlgebraic.cardinalMk_le_max K ℝ
    rw [max_eq_right (Cardinal.mk_le_aleph0_iff.mpr this), Cardinal.mk_real] at h
    exact Cardinal.aleph0_lt_continuum.not_ge h
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat ι
  exact ⟨_,hs.1.comp _ ((Infinite.natEmbedding s).injective.comp hi)⟩

theorem smooth_complex (K : Type) [Field K] [CharZero K] [Algebra K ℂ] :
    Algebra.FormallySmooth K ℂ := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem smooth_adjoin {ι : Type} (x : ι → ℂ) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range x)) ℂ := by
  let A := Algebra.adjoin ℚ (Set.range x)
  let L := IntermediateField.adjoin ℚ (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors _)
  have := smooth_complex L
  exact Algebra.FormallySmooth.comp A L ℂ

theorem dual_lift {A : Type} [CommRing A] [Algebra A ℂ] [Algebra.FormallySmooth A ℂ]
    (v : A →+* DualC) (hv : ∀ a, (v a).fst = algebraMap A ℂ a) :
    ∃ g : ℂ →+* DualC, (∀ x, (g x).fst = x) ∧ ∀ a, g (algebraMap A ℂ a) = v a := by
  let := v.toAlgebra
  let π : DualC →ₐ[A] ℂ := { (fstHom ℂ ℂ ℂ).toRingHom with commutes' := hv }
  have hp : Function.Surjective π := fun x => ⟨inl x,rfl⟩
  have hk : IsNilpotent (RingHom.ker π) := ⟨2,kerIdeal_sq ℂ ℂ⟩
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℂ) π hp hk
  exact ⟨g.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℂ) π hp hk,
    g.commutes⟩

theorem prescribe {ι : Type} {x : ι → ℂ} (hx : AlgebraicIndependent ℚ x) (v : ι → ℂ) :
    ∃ D : Diff, ∀ i, D (x i) = v i := by
  let A := Algebra.adjoin ℚ (Set.range x)
  let w (i : ι) : DualC := ⟨x i,v i⟩
  let u := (MvPolynomial.aeval (R := ℚ) w).comp hx.aevalEquiv.symm.toAlgHom
  have hu (p : MvPolynomial ι ℚ) : u (hx.aevalEquiv p) = MvPolynomial.aeval w p := by
    simp [u]
  have hu' (a : A) : (u a).fst = algebraMap A ℂ a := by
    obtain ⟨p,rfl⟩ := hx.aevalEquiv.surjective a
    rw [hu]
    change ((fstHom ℚ ℂ ℂ).comp (MvPolynomial.aeval w)) p = ↑(hx.aevalEquiv p)
    rw [MvPolynomial.comp_aeval,hx.aevalEquiv_apply_coe]
    rfl
  have := smooth_adjoin x
  obtain ⟨g,hg,ha⟩ := dual_lift u.toRingHom hu'
  let L := ((sndHom ℂ ℂ).toAddMonoidHom.comp g.toAddMonoidHom).toIntLinearMap
  have hl (a b : ℂ) : L (a*b) = a • L b + b • L a := by
    change (g (a*b)).snd = a * (g b).snd + b * (g a).snd
    rw [map_mul,snd_mul,hg,hg,smul_eq_mul,op_smul_eq_mul,mul_comm (g a).snd]
  refine ⟨Derivation.mk' L hl, fun i => ?_⟩
  have he := ha (hx.aevalEquiv (MvPolynomial.X i))
  change g (↑(hx.aevalEquiv (MvPolynomial.X i))) = u (hx.aevalEquiv (MvPolynomial.X i)) at he
  rw [hu,hx.aevalEquiv_apply_coe,MvPolynomial.aeval_X,MvPolynomial.aeval_X] at he
  exact congrArg snd he

theorem diff_I (D : Diff) : D Complex.I = 0 := by
  have h := D.leibniz Complex.I Complex.I
  rw [Complex.I_mul_I,map_neg,D.map_one_eq_zero,neg_zero,smul_eq_mul,← two_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))).resolve_left
    Complex.I_ne_zero

theorem independent_pair (ι : Type) [Countable ι] :
    ∃ z : ι → ℂ, ∀ u v : ι → ℂ, ∃ D : Diff,
      (∀ i, D (z i) = u i) ∧ (∀ i, D (conj (z i)) = v i) := by
  obtain ⟨x,hx⟩ := independent_reals (Bool × ι)
  let r := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hr : AlgebraicIndependent ℚ (fun i => (x i : ℂ)) := hx.map (f := r) r.injective.injOn
  refine ⟨fun i => x (false,i) + (x (true,i) : ℂ) * Complex.I,?_⟩
  intro u v
  let w (a : Bool × ι) := if a.1 then (v a.2 - u a.2) * Complex.I / 2 else (u a.2 + v a.2) / 2
  obtain ⟨D,hd⟩ := prescribe hr w
  have h (i : ι) : D ((x (true,i) : ℂ) * Complex.I) = (u i - v i) / 2 := by
    rw [D.leibniz,diff_I,hd,smul_zero,zero_add,smul_eq_mul]
    simp only [w,ite_true]
    linear_combination (v i - u i) / 2 * Complex.I_sq
  refine ⟨D,?_,?_⟩ <;> intro i
  · rw [map_add,h,hd]
    simp only [w,Bool.false_eq_true,ite_false]
    ring
  · rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,mul_neg,
      map_add,map_neg,h,hd]
    simp only [w,Bool.false_eq_true,ite_false]
    ring

end CriticalFeedback.Pencil
