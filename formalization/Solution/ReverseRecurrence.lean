module

public import Solution.VanishingEvaluation

/-! # The reversed Chebyshev recurrence in the square variable -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation

@[expose] def reverseP : ℕ → RPoly
  | 0 => 1
  | 1 => 1
  | n+2 => reverseP (n+1) + X*reverseP n

theorem reflect_extra {k : ℕ} {p : RPoly} (h : p.natDegree ≤ k) (j : ℕ) :
    reflect (k+j) p = X^j * reflect k p := by
  rw [add_comm]
  simpa only [one_mul,reflect_one] using reflect_mul 1 p (natDegree_one.le.trans (Nat.zero_le j)) h

theorem reflect_P (n : ℕ) : reflect n (P n) = sqSub (reverseP n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P,reverseP,reflect_one]
  | one => simp [P,reverseP]
  | more n h g =>
    rw [P,reverseP,reflect_add,reflect_extra (P_degree n).le 2,
      show n+2 = 1+(n+1) by omega,reflect_mul X _ natDegree_X.le (P_degree _).le,
      reflect_one_X,one_mul,h,g,sqSub_add,sqSub_mul,sqSub_X]

theorem reverseP_degree_le (n : ℕ) : (reverseP n).natDegree ≤ n/2 := by
  have he := natDegree_reflect_le (N := n) (p := P n)
  rw [reflect_P,sqSub_degree,P_degree] at he
  omega

theorem reverseP_top (k : ℕ) :
    (reverseP (2*k)).coeff k = 1 ∧ (reverseP (2*k+1)).coeff k = (k:ℝ)+1 := by
  induction k with
  | zero => simp [reverseP]
  | succ k ih =>
    have ht : (reverseP (2*(k+1))).coeff (k+1) = 1 := by
      have hd := reverseP_degree_le (2*k+1)
      rw [Nat.mul_succ,reverseP,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_X_mul,ih.1,zero_add]
    refine ⟨ht,?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,reverseP,coeff_add,
      show 2*k+1+1 = 2*(k+1) by omega,ht,coeff_X_mul,ih.2,Nat.cast_succ]
    ring

theorem reverseP_monic (k : ℕ) :
    (reverseP (2*k)).Monic ∧ (reverseP (2*k)).natDegree = k := by
  have ht := (reverseP_top k).1
  have he := (reverseP_degree_le (2*k)).trans (by omega : 2*k/2 ≤ k)
  have hd := he.antisymm (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
  exact ⟨show (reverseP (2*k)).coeff _ = 1 by rw [hd,ht],hd⟩

theorem reverseP_odd_degree (k : ℕ) : (reverseP (2*k+1)).natDegree = k := by
  have ht := (reverseP_top k).2
  have he := (reverseP_degree_le (2*k+1)).trans (by omega : (2*k+1)/2 ≤ k)
  exact he.antisymm (le_natDegree_of_ne_zero (ht.trans_ne (by positivity)))

theorem reverseP_zero (n : ℕ) : (reverseP n).eval 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [reverseP]
  | one => simp [reverseP]
  | more n h g => simp [reverseP,g]

theorem coprime_X_of_eval_one {p : RPoly} (h : p.eval 0 = 1) : IsCoprime p X := by
  obtain ⟨A,hA⟩ : X ∣ p-1 := by
    simpa using (dvd_iff_isRoot.mpr (show IsRoot (p-1) 0 from by simp [IsRoot,h]))
  exact ⟨1,-A,by linear_combination hA⟩

theorem reverseP_coprime (n : ℕ) : IsCoprime (reverseP n) (reverseP (n+1)) := by
  induction n with
  | zero => exact isCoprime_one_left
  | succ n h =>
    rw [show reverseP (n+2) = reverseP (n+1)+X*reverseP n by rw [reverseP],add_comm (reverseP (n+1))]
    simpa only [one_mul] using ((coprime_X_of_eval_one (reverseP_zero (n+1))).mul_right
      h.symm).add_mul_right_right 1

theorem reverseP_sq_coprime (n : ℕ) : IsCoprime (sqSub (reverseP n)) (sqSub (reverseP (n+1))) :=
  (reverseP_coprime n).map (expand ℝ 2).toRingHom

theorem reverseP_sq_X (n : ℕ) : IsCoprime (sqSub (reverseP n)) X :=
  coprime_X_of_eval_one (by simp [sqSub,eval_comp,reverseP_zero])

end CriticalFeedback.Dilation
