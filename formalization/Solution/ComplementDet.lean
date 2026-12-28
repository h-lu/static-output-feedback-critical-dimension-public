module

public import Solution.ComplementKernel

/-! # Complementary determinants by two block triangular factorizations

The off-diagonal blocks vanish for two independent reasons, orthogonality
of the coefficient columns and orthogonality of the evaluation blocks.
The two diagonal changes are inverse to each other.
-/
public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation.Move
variable {N m p : ℕ} {A X : Mat ℝ N m} {B Y : Mat ℝ N p}

theorem det_reindex_product (e : Fin m ⊕ Fin p ≃ Fin N)
    (L : Matrix (Fin m ⊕ Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin m ⊕ Fin p) ℝ) :
    (L.submatrix id e).det * (R.submatrix e id).det = (L*R).det := by
  rw [← Matrix.det_mul,submatrix_mul_equiv]
  rfl

theorem pair_det_ne (e : Fin m ⊕ Fin p ≃ Fin N)
    (ha : Frame A) (hb : Frame B) (hab : Aᵀ*B = 0) :
    ((fromCols A B).submatrix e id).det ≠ 0 := by
  apply right_ne_zero_of_mul (a := ((fromRows Aᵀ Bᵀ).submatrix id e).det)
  rw [det_reindex_product,fromRows_mul_fromCols,hab,det_fromBlocks_zero₁₂]
  exact mul_ne_zero (gram_det ha) (gram_det hb)

theorem det_changed_rows (e : Fin m ⊕ Fin p ≃ Fin N)
    (L : Matrix (Fin m ⊕ Fin p) (Fin N) ℝ) (D : Mat ℝ N N) :
    ((L*D).submatrix id e).det = (L.submatrix id e).det * D.det := by
  rw [submatrix_mul _ _ id e _ e.bijective,Matrix.det_mul,det_submatrix_equiv_self]

theorem complement_det (hn : m+p=N) (ha : Frame A) (hb : Frame B) (hab : Aᵀ*B = 0)
    (hx : Frame X) (hy : Frame Y) (hxy : Xᵀ*Y = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ D T : Mat ℝ N N, T*D = 1 → Tᵀ = T →
      (Xᵀ*D*A).det = c * D.det * (Yᵀ*T*B).det := by
  let e := (finSumFinEquiv (m := m) (n := p)).trans (finCongr hn)
  let a := ((fromCols A B).submatrix e id).det
  let x := ((fromCols X Y).submatrix e id).det
  let b := (Bᵀ*B).det
  let y := (Xᵀ*X).det
  have hx' : x ≠ 0 := pair_det_ne e hx hy hxy
  have ha' : a ≠ 0 := pair_det_ne e ha hb hab
  have hb' : b ≠ 0 := gram_det hb
  have hy' : y ≠ 0 := gram_det hx
  refine ⟨a*y/(b*x),div_ne_zero (mul_ne_zero ha' hy') (mul_ne_zero hb' hx'),?_⟩
  intro D T ht hs
  let L := fromRows Xᵀ (Bᵀ*T)
  have hba : Bᵀ*A = 0 := by simpa using congrArg Matrix.transpose hab
  have hd : ((L*D).submatrix id e).det*a = (Xᵀ*D*A).det*b := by
    unfold L a b
    rw [det_reindex_product,fromRows_mul,Matrix.mul_assoc,ht,Matrix.mul_one,
      fromRows_mul_fromCols,hba,det_fromBlocks_zero₂₁]
  have he : (L.submatrix id e).det*x = y*(Yᵀ*T*B).det := by
    unfold L x y
    rw [det_reindex_product,fromRows_mul_fromCols,hxy,det_fromBlocks_zero₁₂,
      ← det_transpose (_ * Y),transpose_mul,transpose_mul,hs,transpose_transpose,Matrix.mul_assoc]
  rw [det_changed_rows] at hd
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (mul_ne_zero hb' hx')]
  linear_combination -x*hd + (a*D.det)*he

end CriticalFeedback.Dilation.Move
