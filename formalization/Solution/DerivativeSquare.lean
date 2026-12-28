module

public import Solution.FactorialSaving

/-! # Contraction of an exterior derivative and recovery of a row -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n : ℕ} (R S Y Z : Vec n) (A B : Form n) (p : RPoly)

theorem insert_wedge :
    insertV (wedge R S) Y = scaleV (applyV R Y) S - scaleV (applyV S Y) R := by
  funext j
  simp only [insertV,wedge,vecMul,dotProduct,of_apply,Pi.sub_apply,scaleV,applyV,
    sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem test_wedge :
    test (wedge R S) Y Z = applyV R Y * applyV S Z - applyV S Y * applyV R Z := by
  rw [test,insert_wedge,applyV_comm,applyV_sub,applyV_comm Z (scaleV _ _),scaleV_applyV,
    applyV_comm Z,scaleV_applyV]

theorem test_sub : test (A-B) Y Z = test A Y Z - test B Y Z := by
  rw [test,insertV,vecMul_sub,applyV_comm,applyV_sub,applyV_comm Z,applyV_comm Z]
  rfl

theorem test_add : test (A+B) Y Z = test A Y Z + test B Y Z := by
  rw [test,insertV,vecMul_add,applyV_comm,applyV_add,applyV_comm Z,applyV_comm Z]
  rfl

theorem test_scaleM : test (scaleM p A) Y Z = p * test A Y Z := by
  rw [test,insertV,show scaleM p A = p • A from rfl,vecMul_smul]
  exact scaleV_applyV _ _ _

theorem derivative_applyV :
    derivative (applyV R Y) = applyV (deriv R 1) Y + applyV R (deriv Y 1) := by
  simp only [applyV,derivative_sum,derivative_mul,sum_add_distrib]
  rfl

theorem test_self (hr : applyV R Y = 0) :
    test (wedge R (deriv R 1)) Y (deriv Y 1) = applyV R (deriv Y 1)^2 := by
  have h := derivative_applyV R Y
  rw [hr,map_zero,eq_comm,add_eq_zero_iff_eq_neg] at h
  rw [test_wedge,hr,h]
  ring

theorem derivativeSquare : DerivativeSquare := by
  intro n R S Y hr hs
  rw [variation,test_sub,test_scaleM,test_self R _ hr,test_self S _ hs]

theorem parts_applyV (U : Vec n) (x : Fin n → ℝ) :
    applyV U (constV x) = sqSub (applyV (part 0 U) (constV x)) +
      X * sqSub (applyV (part 1 U) (constV x)) := by
  have h (p : Vec n) : sqSub (applyV p (constV x)) = ∑ i, sqSub (p i) * C (x i) := by
    simp [sqSub,applyV,constV,Polynomial.sum_comp,mul_comp]
  rw [h,h,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change U i * C (x i) = sqSub (evenPart (U i)) * C (x i) + X * (sqSub (oddPart (U i)) * C (x i))
  rw [← mul_assoc,← add_mul,← parts_eq]

variable {R S Y Z} {U : Vec n}

theorem isometry.injective (h : isometry U) {x : Fin n → ℝ} (he : applyV U (constV x) = 0) :
    x = 0 := by
  have hx := h x
  rw [he,show coeffNorm 0 = 0 by simp [coeffNorm],zero_pow (by decide : 2 ≠ 0)] at hx
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp
    hx.symm i (mem_univ _))

theorem isometry.recover (h : isometry U) (d : ℕ) (hy : gradeV d Y)
    (hk : ∀ i, applyV (part 0 U) (deriv Y i) = 0 ∧ applyV (part 1 U) (deriv Y i) = 0) :
    Y = 0 := by
  induction d generalizing Y with
  | _ =>
    have hd : deriv Y 1 = 0 := by
      first
      | exact deriv_above hy (by decide)
      | apply ‹∀ {Y : Vec n}, _›
        · exact gradeV_nat.mpr fun i =>
            (natDegree_derivative_le (Y i)).trans (by have := gradeV_nat.mp hy i;omega)
        · intro i
          rw [← deriv_add]
          exact hk _
    have he : Y = constV (vCoeff Y 0) := funext fun i =>
      eq_C_of_derivative_eq_zero (show derivative (Y i) = 0 from congrFun hd i)
    have h0 := hk 0
    rw [deriv_zero,he] at h0
    have hx := h.injective (x := vCoeff Y 0) (by rw [parts_applyV,h0.1,h0.2];simp)
    rw [he,hx]
    funext i
    simp [constV]

theorem coefficientTest : CoefficientTest := by
  intro n U Y h hk
  apply h.recover (∑ i, (Y i).natDegree)
  · exact gradeV_nat.mpr fun i => single_le_sum (f := fun i => (Y i).natDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  · exact fun i => hk (i+1) i (by omega)

end CriticalFeedback.Dilation
