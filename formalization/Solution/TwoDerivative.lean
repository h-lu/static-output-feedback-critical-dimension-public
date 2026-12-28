module

public import Solution.TwoDescent
public import Mathlib.RingTheory.Polynomial.Wronskian

/-! # Differentiation at the last stage of the two-output descent -/

public section
noncomputable section
open Polynomial

namespace CriticalFeedback

variable {f g : RPoly} {s d ℓ : ℕ}

theorem Independent.cancel_common {a F G : RPoly} (h : Independent (a*F) (a*G)) :
    Independent F G := by
  intro x y he
  apply h x y
  rw [mul_left_comm (C x),mul_left_comm (C y),← mul_add,he,mul_zero]

theorem Independent.wronskian_ne (h : Independent f g) :
    f * derivative g - g * derivative f ≠ 0 := by
  obtain ⟨a,F,G,ha,hcp,rfl,rfl⟩ := coprime_factor (g := g) h.left
  have hp := h.cancel_common.pos
  have hw : wronskian F G ≠ 0 := by
    rw [Ne, hcp.wronskian_eq_zero_iff,derivative_eq_zero,derivative_eq_zero]
    omega
  have he : a * F * derivative (a * G) - a * G * derivative (a * F) =
      a^2 * wronskian F G := by
    rw [derivative_mul,derivative_mul,wronskian]
    ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ ha) hw

theorem wronskian_bound (hf : f.natDegree ≤ s) (hg : g.natDegree ≤ s) (hs : 1 ≤ s) :
    (f * derivative g - g * derivative f).natDegree ≤ 2*s-2 := by
  have ha : (derivative f).natDegree ≤ s-1 := (natDegree_derivative_le f).trans (by omega)
  have hb : (derivative g).natDegree ≤ s-1 := (natDegree_derivative_le g).trans (by omega)
  have hl : (f * derivative g - g * derivative f).natDegree ≤ s + (s-1) :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hf hb))
      (natDegree_mul_le.trans (Nat.add_le_add hg ha)))
  have hc : (f * derivative g - g * derivative f).coeff (s + (s-1)) = 0 := by
    rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le hf hb,
      coeff_mul_add_eq_of_natDegree_le hg ha, coeff_derivative, coeff_derivative,
      Nat.sub_add_cancel hs]
    ring
  by_contra! hn
  have he : s + (s-1) = (f * derivative g - g * derivative f).natDegree := by omega
  rw [he, coeff_natDegree, leadingCoeff_eq_zero] at hc
  rw [hc, natDegree_zero] at hn
  omega

namespace Two

theorem derivative_factor (B : Fin ℓ → RPoly) :
    alternating (fun p => derivative p) B f g =
      (∑ i, B i^2) * (f * derivative g - g * derivative f) := by
  rw [alternating, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [bracket, derivative_mul, derivative_mul]
  ring

theorem doubled_odd {B D : Fin ℓ → RPoly} (hd : Odd d)
    (h : Independent f g) (hs : max f.natDegree g.natDegree ≤ d/2)
    (hne : B ≠ 0 ∨ D ≠ 0) (hb : ∀ i, (B i).natDegree ≤ d/2 - max f.natDegree g.natDegree ∧
      (D i).natDegree ≤ d/2 - max f.natDegree g.natDegree) :
    let v := alternating (fun p => derivative p) B f g + alternating (fun p => derivative p) D f g
    v = (∑ i, (B i^2 + D i^2)) * (f * derivative g - g * derivative f) ∧
      v ≠ 0 ∧ v.natDegree ≤ d-3 := by
  dsimp only
  rw [derivative_factor,derivative_factor,← add_mul,← Finset.sum_add_distrib]
  refine ⟨rfl, mul_ne_zero ?_ h.wronskian_ne, ?_⟩
  · intro he
    have hf := sumsquares_eq_zero (B := B) (D := D) (w := 1)
      (by simp) (by simpa using he)
    exact hne.elim (fun H => H hf.1) (fun H => H hf.2)
  · have hd' : (∑ i, (B i^2 + D i^2)).natDegree ≤ 2*(d/2 - max f.natDegree g.natDegree) := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply (natDegree_add_le _ _).trans
      rw [natDegree_pow,natDegree_pow]
      exact max_le (Nat.mul_le_mul_left _ (hb i).1) (Nat.mul_le_mul_left _ (hb i).2)
    have hw := wronskian_bound (le_max_left _ _) (le_max_right _ _) h.pos
    have hp := h.pos
    obtain ⟨r,hr⟩ := hd
    exact natDegree_mul_le.trans ((Nat.add_le_add hd' hw).trans (by omega))

theorem doubled_even {B D : Fin ℓ → RPoly} {M : RPoly → RPoly} {T : RPoly}
    (hm : Works (d/2) (2*ℓ) T M) (h : Independent f g)
    (hs : max f.natDegree g.natDegree ≤ d/2)
    (hne : B ≠ 0 ∨ D ≠ 0) (hb : ∀ i, (B i).natDegree ≤ d/2 - max f.natDegree g.natDegree ∧
      (D i).natDegree ≤ d/2 - max f.natDegree g.natDegree) :
    OffLine (alternating M B f g + alternating M D f g) T := by
  rw [two_mul] at hm
  have hg : Fin.append B D ≠ 0 := by
    intro he
    rcases hne with ht|ht
    · exact ht (funext fun i => (Fin.append_left B D i).symm.trans (congrFun he _))
    · exact ht (funext fun i => (Fin.append_right B D i).symm.trans (congrFun he _))
  have ha := hm.2 _ f g (Fin.append B D) ⟨h.pos,hs,le_max_left _ _,le_max_right _ _,h,hg,by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (hb j).1
    · rw [Fin.append_right]
      exact (hb j).2⟩
  simpa only [alternating,Fin.sum_univ_add,Fin.append_left,Fin.append_right] using ha

theorem offLine_shorter {T : RPoly} (hn : f ≠ 0) (hd : f.natDegree < T.natDegree) :
    OffLine f T := by
  rintro c rfl
  have hc : c ≠ 0 := fun h => hn (by rw [h,C_0,zero_mul])
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)] at hd
  exact (lt_irrefl _ hd)

end Two
end CriticalFeedback
