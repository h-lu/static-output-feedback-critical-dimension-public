module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial images in finite coordinates

A lower dimensional polynomial image, or the image of a hypersurface
under a polynomial map between spaces of equal dimension, satisfies a
nonzero polynomial relation. In the latter case, first remove the largest
power of the hypersurface equation dividing a relation.
-/

public section
noncomputable section
open MvPolynomial

namespace CriticalFeedback
variable {ι κ K : Type} [Field K]

theorem eval_subst (p : MvPolynomial κ K) (f : κ → MvPolynomial ι K) (x : ι → K) :
    eval x (aeval f p) = eval (fun i => eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,aeval_X,eval_X,hp]

theorem eval_option (p : MvPolynomial (Option κ) K)
    (f : κ → MvPolynomial ι K) (g : MvPolynomial ι K) :
    aeval (fun i => i.elim g f) p = Polynomial.eval₂RingHom (aeval f).toRingHom g
      (optionEquivLeft K κ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => cases i <;> rw [map_mul, map_mul, map_mul, hp] <;> simp

theorem eval_zero_fiber (p : Polynomial (MvPolynomial κ K))
    (f : κ → MvPolynomial ι K) (g : MvPolynomial ι K) (x : ι → K) (hx : eval x g = 0) :
    eval x (Polynomial.eval₂RingHom (aeval f).toRingHom g p) =
      eval (fun i => eval x (f i)) (p.coeff 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add,hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    cases n
    · simp only [pow_zero, mul_one, Polynomial.coeff_C, ite_true, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact eval_subst _ _ _
    · simp [hx]

variable [Fintype ι] [Fintype κ]

theorem polynomial_dependence (f : κ → MvPolynomial ι K)
    (h : Fintype.card ι < Fintype.card κ) :
    ∃ p : MvPolynomial κ K, p ≠ 0 ∧ aeval f p = 0 := by
  by_contra! hn
  have ha : AlgebraicIndependent K f := algebraicIndependent_iff.mpr
    (fun p hp => by_contra fun hne => hn p hne hp)
  have hl := ha.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hl
  exact h.not_ge (by simpa using hl)

theorem lower_image (f : κ → MvPolynomial ι K) (h : Fintype.card ι < Fintype.card κ) :
    ∃ p : MvPolynomial κ K, p ≠ 0 ∧ ∀ x : ι → K,
      eval (fun i => eval x (f i)) p = 0 := by
  obtain ⟨p,hp,he⟩ := polynomial_dependence f h
  exact ⟨p,hp,fun x => by rw [← eval_subst, he, map_zero]⟩

theorem hypersurface_image (f : κ → MvPolynomial ι K) {g : MvPolynomial ι K}
    (h : Fintype.card ι ≤ Fintype.card κ) (hg : g ≠ 0) :
    ∃ p : MvPolynomial κ K, p ≠ 0 ∧ ∀ x : ι → K, eval x g = 0 →
      eval (fun i => eval x (f i)) p = 0 := by
  obtain ⟨p,hp,he⟩ := polynomial_dependence (fun i : Option κ => i.elim g f)
    (by rw [Fintype.card_option]; exact Nat.lt_succ_of_le h)
  rw [eval_option] at he
  have hp' : optionEquivLeft K κ p ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft K κ).injective).mpr hp
  obtain ⟨q,hq,hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp' 0
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq hnd
  have ex : Polynomial.eval₂RingHom (aeval (R := K) f).toRingHom g Polynomial.X = g := by simp
  rw [hq, map_mul, map_pow, ex] at he
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hg)
  refine ⟨q.coeff 0, hnd, fun x hx => ?_⟩
  rw [← eval_zero_fiber q f g x hx, hz, map_zero]

end CriticalFeedback
