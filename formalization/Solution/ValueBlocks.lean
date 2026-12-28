module

public import Solution.PairedBlocks

/-! # Evaluation of the two polynomial determinant presentations -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {m p D E k l : ℕ} {q : ℝ}

@[expose] def weightedRows (D E : ℕ) (q : ℝ) (Z : Mat ℝ (D+1+(E+1)) p) : Generators p :=
  ⟨fun j => ∑ i : Fin (E+1), monomial i.val (lagrange E q i * Z (Fin.natAdd (D+1) i) j),
   fun j => ∑ i : Fin (D+1), monomial i.val (lagrange D q i * Z (Fin.castAdd (E+1) i) j)⟩

theorem eval_step_column (A : Mat ℝ (D+1) m) (r : ℕ) (j : Fin m) (z : ℝ) :
    (step q (column A) r j).eval z =
      ∑ i : Fin (D+1), q^(r*i.val)*z^i.val*A i j := by
  change ((column A j).comp (C (q^r)*X)).eval z = _
  rw [eval_comp,eval_mul,eval_C,eval_X,column,eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [eval_monomial,mul_pow,← pow_mul,mul_comm]

theorem eval_primal (hm : k+l=m) (A : Mat ℝ (D+1) m) (B : Mat ℝ (E+1) m) (z : ℝ) :
    (primal D E hm q)ᵀ * change D E z * stack A B =
      (shiftRows k q ⟨column A,column B⟩).map (Polynomial.eval z) := by
  subst m
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_add]
  refine Fin.addCases ?_ ?_ i
  · intro i
    simp [primal,splitIndex,change,Matrix.mul_diagonal,degrees,powers,shiftRows,
      eval_step_column]
  intro i
  simp [primal,splitIndex,change,Matrix.mul_diagonal,degrees,powers,shiftRows,
    eval_step_column]

theorem primal_det (hm : k+l=m) (H : Generators m) (hf : gradeV D H.F) (hg : gradeV E H.G)
    (q z : ℝ) :
    ((primal D E hm q)ᵀ * change D E z * stack (coefficients D H.F) (coefficients E H.G)).det =
      (shiftedDet k q 0 H).eval z := by
  rw [eval_primal,show column (coefficients D H.F) = H.F from funext (col_coefficients H.F hf),
    show column (coefficients E H.G) = H.G from funext (col_coefficients H.G hg),shiftRows_eq]
  exact ((evalRingHom z).map_det _).symm

theorem eval_weighted (A : Mat ℝ (D+1) m) (r : ℕ) (j : Fin m) (z : ℝ) :
    (step q (fun j => ∑ i : Fin (D+1), monomial i.val (lagrange D q i*A i j)) r j).eval z =
      ∑ i : Fin (D+1), lagrange D q i * q^(r*i.val)*z^i.val*A i j := by
  simp only [step,dil,Function.comp_apply,dilate,eval_comp,eval_mul,eval_C,eval_X,eval_finsetSum,
    eval_monomial,mul_pow,← pow_mul]
  exact sum_congr rfl fun i _ => by ring

theorem eval_dual (hp : E+1-l+(D+1-k)=p) (Z : Mat ℝ (D+1+(E+1)) p) (z : ℝ) :
    (dual hp q)ᵀ * change D E z * Z =
      (shiftRows (E+1-l) q (weightedRows D E q Z)).map (Polynomial.eval z) := by
  subst p
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_add]
  refine Fin.addCases ?_ ?_ i
  · intro i
    simp [dual,splitIndex,change,degrees,dualPowers,powers,shiftRows,weightedRows]
    exact (eval_weighted (Z.submatrix (Fin.natAdd (D+1)) id) _ _ _).symm
  intro i
  simp [dual,splitIndex,change,degrees,dualPowers,powers,shiftRows,weightedRows]
  exact (eval_weighted (Z.submatrix (Fin.castAdd (E+1)) id) _ _ _).symm

theorem dual_det (hp : E+1-l+(D+1-k)=p) (Z : Mat ℝ (D+1+(E+1)) p) (q z : ℝ) :
    ((dual hp q)ᵀ * change D E z * Z).det =
      (shiftedDet (E+1-l) q 0 (weightedRows D E q Z)).eval z := by
  rw [eval_dual,shiftRows_eq]
  exact ((evalRingHom z).map_det _).symm

end CriticalFeedback.Dilation.Move
