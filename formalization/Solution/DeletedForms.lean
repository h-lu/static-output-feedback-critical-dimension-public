module

public import Solution.MoveRow

/-! # Evaluation of the deleted alternating forms on arbitrary inputs -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n k l a b : ℕ} {q c : ℝ} {H : Generators n} (Y Z T : Vec n)

theorem delMat_first (i : Fin n) (hi : i.val = k+l) :
    delMat k l q H Y Z i = Y := by
  simp [delMat,of_row,hi]

theorem delMat_last (i : Fin n) (hi : i.val = k+l+1) :
    delMat k l q H Y Z i = Z := by
  simp [delMat,of_row,hi,show ¬ k+l+1 < k by omega]

theorem delMat_F (i : Fin n) (hi : i.val < k) :
    delMat k l q H Y Z i = step q H.F (i.val+1) := by
  simp [delMat,of_row,hi]

theorem delMat_G (i : Fin n) (hi : k ≤ i.val) (hj : i.val < k+l) :
    delMat k l q H Y Z i = step q H.G (i.val-k+1) := by
  simp [delMat,of_row,not_lt.mpr hi,hj]

theorem del_update₁ (i : Fin n) (hi : i.val = k+l) :
    (delMat k l q H Y Z).updateRow i T = delMat k l q H T Z := by
  ext j u : 1
  rw [updateRow_apply]
  split
  · subst j
    rw [delMat_first _ _ i hi]
  · simp only [delMat,of_apply,ite_eq_right (by omega : j.val ≠ k+l)]

theorem del_update₂ (hn : n = k+l+2) (i : Fin n) (hi : i.val = k+l+1) :
    (delMat k l q H Y Z).updateRow i T = delMat k l q H Y T := by
  ext j u : 1
  rw [updateRow_apply]
  split
  · subst j
    rw [delMat_last _ _ i hi]
  · simp only [delMat,of_apply]
    split_ifs <;> first | rfl | omega

theorem del_swap (hn : n = k+l+2) :
    (delMat k l q H Y Z).det = -(delMat k l q H Z Y).det := by
  let i : Fin n := ⟨k+l,by omega⟩
  let j : Fin n := ⟨k+l+1,by omega⟩
  have hi : i.val = k+l := rfl
  have hj : j.val = k+l+1 := rfl
  rw [← neg_one_mul,show (-1:RPoly) = C (sign 1) by simp [sign]]
  apply det_move _ _ i j 1 rfl
  · rw [delMat_first _ _ i hi,delMat_last _ _ j hj]
  intro x y h
  rcases h with h|h|h
  · rw [Fin.ext h.2]
    simp only [delMat,of_row,ite_eq_left (by omega : x.val < k+l)]
  · rw [show x = j by omega,show y = i by omega,delMat_first _ _ i hi,delMat_last _ _ j hj]
  · omega

theorem del_eval (hn : n = k+l+2) :
    (delMat k l q H Y Z).det = ∑ j, (∑ i, Y i *
      (delMat k l q H (unitV i) (unitV j)).det) * Z j := by
  let u : Fin n := ⟨k+l,by omega⟩
  let v : Fin n := ⟨k+l+1,by omega⟩
  have he := updateDet_sum Z v (delMat k l q H Y Z)
  simp_rw [del_update₂ _ _ _ hn v rfl] at he
  rw [he]
  refine sum_congr rfl fun j _ => congrArg (· * Z j) ?_
  have hf := updateDet_sum Y u (delMat k l q H Y (unitV j))
  simp_rw [del_update₁ _ _ _ u rfl] at hf
  exact hf.trans (sum_congr rfl fun i _ => mul_comm _ _)

@[expose] def delForm (k l : ℕ) (q : ℝ) (H : Generators n) (c : ℝ) : Form n :=
  Matrix.of fun i j => C c * deleted k l (ν k l) q H (unitV i) (unitV j)

theorem delForm.bounds (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (i j : Fin n) :
    X^(ν k l) ∣ (delMat k l q H (unitV i) (unitV j)).det ∧
      grade (spanGrade a b k l) (delMat k l q H (unitV i) (unitV j)).det :=
  del_bounds hn q hf hg (p := none) (r := none) (Y := unitV i) (Z := unitV j)
    (grade_unitV _) (grade_unitV _)

theorem delForm.clear (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (i j : Fin n) :
    X^(ν k l) * delForm k l q H c i j = C c * (delMat k l q H (unitV i) (unitV j)).det := by
  rw [delForm,of_apply,mul_left_comm]
  exact congrArg (C c * ·) (Xpow_div (delForm.bounds (q := q) hn hf hg i j).1)

theorem delForm.gradeM (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G) :
    gradeM (cap a b k l) (delForm k l q H c) := by
  intro i j
  have he := (delForm.bounds (q := q) hn hf hg i j).2.scale c
  rw [← delForm.clear hn hf hg,spanGrade] at he
  exact he.strip.mono (by omega)

theorem delForm.test_eq (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G) :
    X^(ν k l) * test (delForm k l q H c) Y Z = C c * (delMat k l q H Y Z).det := by
  rw [del_eval _ _ hn]
  simp only [test,applyV,insertV,vecMul,dotProduct,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,mul_left_comm,delForm.clear hn hf hg]
  ring

theorem delForm.insert_eq (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (j : Fin n) :
    X^(ν k l) * insertV (delForm k l q H c) Y j = C c * (delMat k l q H Y (unitV j)).det := by
  simpa only [test,applyV_unitV] using
    (delForm.test_eq (q := q) (c := c) Y (unitV j) hn hf hg)

end CriticalFeedback.Dilation
