module

public import Solution.TermExpansion
public import Solution.StrictLimit

/-! # The two monic recurrences and differentiation -/

public section
noncomputable section
open Polynomial
namespace CriticalFeedback

theorem S_shape (n : ℕ) : (S n).Monic ∧ (S n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [S]
  | one => simp [S]
  | more n h g =>
    have he : (X*S (n+1)).natDegree = n+2 := by rw [natDegree_X_mul g.1.ne_zero,g.2]
    have ht : (S n).natDegree < (X*S (n+1)).natDegree := by rw [h.2,he];omega
    rw [S]
    exact ⟨(monic_X.mul g.1).sub_of_left (degree_lt_degree ht),
      (natDegree_sub_eq_left_of_natDegree_lt ht).trans he⟩

namespace Dilation

theorem P_shape (n : ℕ) : (P n).Monic ∧ (P n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h g =>
    have he : (X*P (n+1)).natDegree = n+2 := by rw [natDegree_X_mul g.1.ne_zero,g.2]
    have ht : (P n).natDegree < (X*P (n+1)).natDegree := by rw [h.2,he];omega
    rw [P]
    exact ⟨(monic_X.mul g.1).add_of_left (degree_lt_degree ht),
      (natDegree_add_eq_left_of_natDegree_lt ht).trans he⟩

theorem P_degree (n : ℕ) : (P n).natDegree = n := (P_shape n).2

theorem P_top (n : ℕ) : (P n).coeff n = 1 := by
  simpa only [P_degree] using (P_shape n).1.coeff_natDegree

theorem P_coprime (n : ℕ) : IsCoprime (P n) (P (n+1)) := by
  induction n with
  | zero => exact isCoprime_one_left
  | succ n h =>
    rw [show P (n+2) = X*P (n+1)+P n by rw [P],add_comm (X*_)]
    exact h.symm.add_mul_right_right X

theorem P_axis (n : ℕ) (y : ℝ) :
    axis (P n) y = Complex.I^n * (((S n).eval y : ℝ) : ℂ) := by
  unfold axis
  induction n using Nat.twoStepInduction with
  | zero => simp [P,S]
  | one => simp [P,S]
  | more n h g =>
    rw [P,S,eval₂_add,eval₂_mul,eval₂_X,g,h,eval_sub,eval_mul,eval_X,
      Complex.ofReal_sub,Complex.ofReal_mul,pow_add _ n 2,pow_succ _ n,Complex.I_sq]
    linear_combination Complex.I^n * (y:ℂ) * (((S (n+1)).eval y : ℝ) : ℂ) * Complex.I_sq

theorem P_derivative (n : ℕ) :
    (X^2+4) * derivative (P (n+1)) =
      C (n+1 : ℝ) * X * P (n+1) + C (2*(n+2 : ℝ)) * P n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [P];rw [map_ofNat];ring
  | one => norm_num [P,derivative_mul];simp only [map_ofNat];ring
  | more n h g =>
    rw [show P (n+2+1) = X*P (n+2)+P (n+1) by rw [P],derivative_add,derivative_mul,derivative_X,one_mul,mul_add,mul_add,
      mul_left_comm _ X,g,h]
    rw [show P (n+2) = X*P (n+1)+P n by rw [P]]
    push_cast
    simp only [map_add,map_mul,map_one,map_ofNat]
    ring

theorem P_product_top {f : RPoly} {k : ℕ} (j : ℕ) (h : f.natDegree ≤ k) :
    (P j * f).coeff (j+k) = f.coeff k := by
  rw [coeff_mul_add_eq_of_natDegree_le (P_degree j).le h,P_top,one_mul]

end Dilation
end CriticalFeedback
