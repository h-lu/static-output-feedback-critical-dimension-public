module

public import Solution.CommonGrades

/-! # Moving a single row across an interval -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem succAbove_index (i : Fin (n+1)) (x : Fin n) :
    (i.succAbove x).val = if x.val < i.val then x.val else x.val+1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt i x (by assumption)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc i x (by change i.val ≤ x.val;omega)]
    rfl

theorem sign_step (k : ℕ) : sign (k+1) = -sign k := by
  simp [sign,pow_succ]

theorem det_move (M N : Form n) (i j : Fin n) (k : ℕ) (hij : j.val = i.val+k)
    (hi : M i = N j)
    (h : ∀ x y : Fin n,
      (x.val < i.val ∧ y.val = x.val ∨
       i.val < x.val ∧ x.val ≤ j.val ∧ y.val+1 = x.val ∨
       j.val < x.val ∧ y.val = x.val) → M x = N y) :
    M.det = C (sign k) * N.det := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he (c : Fin (n+1)) :
        M.submatrix i.succAbove c.succAbove = N.submatrix j.succAbove c.succAbove := by
      ext u v : 1
      rw [submatrix_apply,submatrix_apply,h (i.succAbove u) (j.succAbove u) (by
        rw [succAbove_index,succAbove_index];split_ifs <;> omega)]
    rw [Matrix.det_succ_row M i,Matrix.det_succ_row N j,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [he,hi,hij,show i.val+k+c.val = k+(i.val+c.val) by omega,pow_add _ k,
      ← mul_assoc,← mul_assoc,← mul_assoc,show C (sign k) = (-1:RPoly)^k by simp [sign],
      ← mul_pow]
    simp

theorem del_F_update {f g : ℕ} (hn : n = f+g+1) (hf : 1 ≤ f)
    (q : ℝ) (H : Generators n) (Y Z : Vec n) (r : Fin n) (hr : r.val = f-1) :
    ((baseMat f g 1 q H Y).updateRow r Z).det =
      -(C (sign g) * (delMat (f-1) g q H Y Z).det) := by
  let t : Fin n := ⟨f+g,by omega⟩
  have ht : t.val = f+g := rfl
  rw [← neg_mul,← map_neg,← sign_step]
  apply det_move _ _ r t (g+1) (by omega)
  · rw [updateRow_self]
    simp [delMat,of_row,ht,show ¬ f+g < f-1 by omega,
      show ¬ f+g < f-1+g by omega,show f ≠ f-1 by omega]
  intro i j hij
  have hne : i ≠ r := by omega
  funext u
  simp only [updateRow_apply,hne,ite_false,baseMat,delMat,of_apply]
  split_ifs <;> first | omega | congr 2
  all_goals omega

theorem del_G_update {f g : ℕ} (hn : n = f+g+1) (hg : 1 ≤ g)
    (q : ℝ) (H : Generators n) (Y Z : Vec n) (r : Fin n) (hr : r.val = f+g-1) :
    ((baseMat f g 1 q H Y).updateRow r Z).det =
      -(delMat f (g-1) q H Y Z).det := by
  let t : Fin n := ⟨f+g,by omega⟩
  have ht : t.val = f+g := rfl
  rw [← neg_one_mul,show (-1:RPoly) = C (sign 1) by simp [sign]]
  apply det_move _ _ r t 1 (by omega)
  · rw [updateRow_self]
    simp [delMat,of_row,ht,show ¬ f+g < f+(g-1) by omega,show g ≠ g-1 by omega]
  intro i j hij
  have hne : i ≠ r := by omega
  funext u
  simp only [updateRow_apply,hne,ite_false,baseMat,delMat,of_apply]
  split_ifs <;> first | omega | congr 2
  all_goals omega

end CriticalFeedback.Dilation
