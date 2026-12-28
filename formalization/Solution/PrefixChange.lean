module

public import Solution.TopSelection

/-! # Triangular change from differences to evaluations -/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation

variable (q c : ℝ)

@[expose] def co : ℕ → ℕ → ℝ
  | 0,j => if j = 0 then 1 else 0
  | i+1,0 => co i 0
  | i+1,j+1 => co i (j+1)*q^(j+1) + co i j * q^j

theorem co_above {i j : ℕ} (h : i < j) : co q i j = 0 := by
  induction i generalizing j with
  | zero => simp [co,show j ≠ 0 by omega]
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [co,ih (by omega),ih (by omega),zero_mul,zero_mul,add_zero]

theorem co_diag (i : ℕ) : co q i i = q^(i.choose 2) := by
  induction i with
  | zero => simp [co]
  | succ i ih =>
    rw [co,co_above q (by omega),zero_mul,zero_add,ih,← pow_add,Nat.choose_succ_succ,
      Nat.choose_one_right,add_comm]

theorem φ_comp (i : ℕ) : (φ q c i).comp (φ q c 1) = φ q c (i+1) := by
  simp only [φ,add_comp,C_comp,mul_comp,sub_comp,X_comp,pow_zero,one_mul,add_sub_cancel_left,
    pow_succ,map_mul,mul_assoc]

@[expose] def stepped (f : RPoly) (j : ℕ) := (X-C c)^j * (diff q c)^[j] f

theorem stepped_comp (f : RPoly) (j : ℕ) :
    (stepped q c f j).comp (φ q c 1) =
      C (q^j) * (stepped q c f j + stepped q c f (j+1)) := by
  unfold stepped
  rw [mul_comp,pow_comp,sub_comp,C_comp,X_comp,
    Function.iterate_succ_apply',pow_succ,mul_assoc _ _ (diff _ _ _),mul_diff,
    ← mul_add,add_sub_cancel]
  simp only [φ,pow_one,add_sub_cancel_left,mul_pow,map_pow,mul_assoc]

theorem co_sum (f : ℕ → RPoly) (i : ℕ) :
    ∑ j ∈ range (i+1), C (co q i j) * (C (q^j) * (f j + f (j+1))) =
      ∑ j ∈ range (i+2), C (co q (i+1) j) * f j := by
  simp only [mul_add,← mul_assoc,← map_mul,sum_add_distrib]
  rw [show ∑ j ∈ range (i+1), C (co q i j*q^j)*f j =
      ∑ j ∈ range (i+2), C (co q i j*q^j)*f j by
        rw [sum_range_succ _ (i+1),co_above q (by omega),zero_mul,C_0,zero_mul,add_zero]]
  rw [sum_range_succ' _ (i+1),sum_range_succ' (fun j => C (co q (i+1) j) * f j)]
  simp only [co,pow_zero,mul_one,map_add,add_mul,sum_add_distrib]
  abel

theorem shift_sum (f : RPoly) (i : ℕ) :
    f.comp (φ q c i) = ∑ j ∈ range (i+1), C (co q i j) * stepped q c f j := by
  induction i with
  | zero => simp [φ,co,stepped]
  | succ i ih =>
    rw [← φ_comp,← comp_assoc,ih,Polynomial.sum_comp,← co_sum]
    simp only [mul_comp,C_comp,stepped_comp]

theorem transform (f : RPoly) {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, C (co q i.val j.val) * (X-C c)^j.val * (diff q c)^[j.val] f =
      f.comp (φ q c i.val) := by
  rw [shift_sum]
  simp only [mul_assoc]
  change (∑ j : Fin n, C (co q i.val j.val) * stepped q c f j.val) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j => C (co q i.val j) * stepped q c f j)]
  symm
  apply sum_subset (range_mono i.isLt)
  intro j _ hj
  rw [co_above q (by simp only [mem_range] at hj;omega),C_0,zero_mul]

theorem choose_sum (n : ℕ) : (∑ j : Fin n, j.val.choose 2) = n.choose 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2)]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

end CriticalFeedback.Dilation

