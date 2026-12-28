module

public import Solution.ComplementDet

/-! # Two simultaneous blocks and the interchange in the complementary pair -/
public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation.Move
variable {m p D E k l : ℕ} {q : ℝ}

@[expose] def splitIndex (h : k+l=m) : Fin m ≃ Fin k ⊕ Fin l :=
  (finCongr h.symm).trans finSumFinEquiv.symm

@[expose] def primal (D E : ℕ) (h : k+l=m) (q : ℝ) : Mat ℝ (D+1+(E+1)) m :=
  (fromBlocks (powers D k q) 0 0 (powers E l q)).submatrix finSumFinEquiv.symm (splitIndex h)

@[expose] def dual (h : E+1-l+(D+1-k)=p) (q : ℝ) : Mat ℝ (D+1+(E+1)) p :=
  (fromBlocks 0 (dualPowers D k q) (dualPowers E l q) 0).submatrix
    finSumFinEquiv.symm (splitIndex h)

theorem frame_gram {N : ℕ} {A : Mat ℝ N m} (h : (Aᵀ*A).det ≠ 0) : Frame A :=
  le_antisymm A.rank_le_width ((frame_iff_det.mpr h).symm.le.trans (rank_mul_le_right _ _))

theorem primal_frame (hm : k+l=m) (hk : k ≤ D+1) (hl : l ≤ E+1) (hq : validQ q) :
    Frame (primal D E hm q) := by
  apply frame_gram
  rw [primal,transpose_submatrix,submatrix_mul_equiv,det_submatrix_equiv_self,
    fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [det_fromBlocks_zero₁₂]
  exact mul_ne_zero (gram_det (powers_frame hk hq)) (gram_det (powers_frame hl hq))

theorem dual_frame_pair (hp : E+1-l+(D+1-k)=p) (hq : validQ q) : Frame (dual hp q) := by
  apply frame_gram
  rw [dual,transpose_submatrix,submatrix_mul_equiv,det_submatrix_equiv_self,
    fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [det_fromBlocks_zero₁₂]
  exact mul_ne_zero (gram_det (dual_frame _ _ hq)) (gram_det (dual_frame _ _ hq))

theorem primal_orthogonal (hm : k+l=m) (hp : E+1-l+(D+1-k)=p) (hq : validQ q) :
    (primal D E hm q)ᵀ * dual hp q = 0 := by
  rw [primal,dual,transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,powers_dual _ _ hq,
    fromBlocks_zero,submatrix_zero]
  rfl

@[expose] def degrees (D E : ℕ) := Fin.append (fun i : Fin (D+1) => i.val) (fun i : Fin (E+1) => i.val)
@[expose] def change (D E : ℕ) (z : ℝ) := diagonal (fun i => z^(degrees D E i))

theorem change_inverse (D E : ℕ) {z : ℝ} (hz : z ≠ 0) :
    change D E z⁻¹ * change D E z = 1 := by
  simp only [change,diagonal_mul_diagonal,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hz),diagonal_one]

theorem change_det (D E : ℕ) (z : ℝ) :
    (change D E z).det = z^((D+1).choose 2+(E+1).choose 2) := by
  rw [change,det_diagonal,prod_pow_eq_pow_sum,Fin.sum_univ_add]
  simp only [degrees,Fin.append_left,Fin.append_right,sum_fin_val]

end CriticalFeedback.Dilation.Move
