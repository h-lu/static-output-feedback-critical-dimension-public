module

public import Solution.TailRows

/-! # The surviving cross term after subtracting the interpolation -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℝ} {x : Sample s}

theorem interp_zero (hx : sampleAt s q x) (m : ℕ) :
    applyV (dil q (covector s q x)) (interpRow s q x.rows.G m) = 0 := by
  simp only [applyV,interpRow,Finset.sum_apply,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  change applyV _ (scaleV _ _) = 0
  rw [applyV_scaleV,hx.shiftG _ (by omega) (by omega),mul_zero]

@[expose] def crossRow (hs : s.valid) (q : ℝ) (G : Vec s.n) :=
  scaleV (C (fit s q 0 (lastIndex hs.2.1))) (residualRow s q G 1) -
    scaleV (C (fit s q 1 (lastIndex hs.2.1))) (residualRow s q G 0)

theorem cross_coeff (hs : s.valid) (q : ℝ) (G : Vec s.n) (k : ℕ) (i : Fin s.n) :
    (crossRow hs q G i).coeff k = crossWeight hs q k * (G i).coeff k := by
  simp only [crossRow,Pi.sub_apply,scaleV,coeff_sub,coeff_C_mul,residual_coeff,crossWeight,
    sub_mul,mul_assoc]

theorem cross_grade (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    gradeV (jBase s) (crossRow hs q x.rows.G) :=
  fun i => ((residual_grade hs hq hx 1 i).scale _).sub ((residual_grade hs hq hx 0 i).scale _)

theorem test_interp (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) (hb : x.β = 1)
    (m : ℕ) (Y : Vec s.n) :
    test (MW s q x) (interpRow s q x.rows.G m) Y =
      C (fit s q m (lastIndex hs.2.1)) * (X^(s.g-1) * applyV (dil q (covector s q x)) Y) := by
  rw [test,interpRow,hx.MW_fit hs hq hb,scaleV_applyV,scaleV_applyV]

theorem test_tail (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) (hb : x.β = 1) :
    test (MW s q x) (tailRow s x.rows.G 0) (tailRow s x.rows.G 1) =
    test (MW s q x) (residualRow s q x.rows.G 0) (residualRow s q x.rows.G 1) +
      X^(s.g-1) * applyV (dil q (covector s q x)) (crossRow hs q x.rows.G) := by
  have he (m : ℕ) : tailRow s x.rows.G m =
      residualRow s q x.rows.G m + interpRow s q x.rows.G m := (sub_add_cancel _ _).symm
  rw [he 0,he 1,test_add_left,test_add_right,hx.MW_swap hs (residualRow s q x.rows.G 0) (interpRow s q x.rows.G 1),
    test_interp hs hq hx hb,test_interp hs hq hx hb,applyV_add,interp_zero hx,
    crossRow,applyV_sub,applyV_scaleV,applyV_scaleV]
  ring

theorem test_top {n j w : ℕ} {A : Form n} {Y Z : Vec n}
    (ha : gradeM w A) (hy : gradeV j Y) (hz : gradeV j Z) :
    (test A Y Z).coeff (w+2*j) =
      ∑ i, ∑ k, (Y k).coeff j * (A k i).coeff w * (Z i).coeff j := by
  have hi : gradeV (↑(j+w:ℕ)) (insertV A Y) := by
    rw [Nat.cast_add];exact ha.insert hy
  rw [test,applyV,finsetSum_coeff,show w+2*j=j+w+j by omega]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul_add_eq_of_natDegree_le (gradeV_nat.mp hi i) (gradeV_nat.mp hz i),
    insertV,vecMul,dotProduct,finsetSum_coeff,sum_mul]
  exact sum_congr rfl fun k _ => congrArg (· * (Z i).coeff j)
    (coeff_mul_add_eq_of_natDegree_le (gradeV_nat.mp hy k) (grade_nat.mp (ha k i)))

theorem residual_top_zero (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    (test (MW s q x) (residualRow s q x.rows.G 0) (residualRow s q x.rows.G 1)).coeff
      (s.w₀+2*jBase s) = 0 := by
  have ha : gradeM s.w₀ (MW s q x) := (deletionIdentity s q x hs hq hx).2.2.2.2.1
  have h := residual_grade hs hq hx
  have he := congrArg (fun f : RPoly => f.coeff (s.w₀+2*jBase s))
    (hx.MW_swap hs (residualRow s q x.rows.G 0) (residualRow s q x.rows.G 1))
  rw [coeff_neg,test_top ha (h 1) (h 0),test_top ha (h 0) (h 1)] at he
  rw [test_top ha (h 0) (h 1)]
  apply eq_zero_of_neg_eq
  rw [neg_eq_iff_eq_neg.mpr he]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  simp only [residual_coeff]
  ring

end CriticalFeedback.Dilation.Move

