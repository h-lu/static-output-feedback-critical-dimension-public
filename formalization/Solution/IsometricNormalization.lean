module

public import Solution.SampleBasis

/-! # Coefficient isometries for simultaneous approximation -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n d : ℕ} {s : Lists} {x : Sample s} {q : ℝ} {U : Vec n}

theorem const_coeff (U : Vec n) (v : Fin n → ℝ) (d : ℕ) (i : Fin (d+1)) :
    (applyV U (constV v)).coeff i.val = (coefficients d U *ᵥ v) i := by
  simp only [applyV,constV,Function.comp_apply,finsetSum_coeff,coeff_mul_C,
    coefficients,mulVec,dotProduct,of_apply]

theorem const_norm (hu : gradeV d U) (v : Fin n → ℝ) :
    coeffNorm (applyV U (constV v))^2 = (coefficients d U *ᵥ v) ⬝ᵥ (coefficients d U *ᵥ v) := by
  have hd : grade (d:ℤ) (applyV U (constV v)) := by
    simpa using hu.apply (grade_constV v)
  rw [coeffNorm_sq (grade_nat.mp hd),coeffDot,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [const_coeff U v d i]

theorem stiefel_dot {A : Mat ℝ n d} (ha : A ∈ stiefel d n) (v : Fin d → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ∑ i, (v i)^2 := by
  change Aᵀ * A = 1 at ha
  rw [dotProduct_mulVec,vecMul_mulVec,ha,vecMul_one]
  simp only [dotProduct,sq]

theorem sampleAt.orthogonal (hx : sampleAt s q x) (hs : s.valid)
    (hf : Frame (coefficients s.h (covector s q x))) :
    ∃ y : Sample s, sampleAt s q y ∧ isometry (covector s q y) ∧ y.J = x.J ∧ y.W = x.W := by
  obtain ⟨D,hd,hA⟩ := normalize_real hf
  let T := (Dᵀ)⁻¹
  have ht : T.det ≠ 0 := by rw [show T = _ from rfl,det_nonsing_inv,Ring.inverse_eq_inv',det_transpose]
                            exact inv_ne_zero hd
  refine ⟨Sample.right x T,hx.right ht,?_,rfl,rfl⟩
  intro v
  have he : rightRow T (constV (D *ᵥ v)) = constV v := by
    rw [right_const,vecMul_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (by rw [det_transpose];exact hd)),vecMul_one]
  rw [← he,hx.right_apply ht,const_norm (hx.Ugrade hs),mulVec_mulVec,stiefel_dot hA]

theorem close_limit {f g : ℕ → RPoly} {J : RPoly} (hj : PolyLimit d f J)
    (hd : ∀ i, grade d (g i))
    (h : ∀ i j, |(g i).coeff j - (f i).coeff j| < 1/((i:ℝ)+1)) : PolyLimit d g J := by
  refine ⟨hj.1,Eventually.of_forall fun i => grade_nat.mp (hd i),fun j => ?_⟩
  have he : Tendsto (fun i => (g i).coeff j - (f i).coeff j) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun i => (h i j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using he.add (hj.coeffs j)

theorem isometricNormalization : IsometricNormalization := by
  rintro s q J W hs hq _ _ ⟨x,hx,hj,hw⟩
  choose y hy hf h₁ h₂ using fun i => (hx i).perturb hs hq
    (one_div_pos.mpr (Nat.cast_add_one_pos i : (0:ℝ) < i+1))
  choose z hz hi hJ hW using fun i => (hy i).orthogonal hs (hf i)
  refine ⟨z,⟨hz,?_,?_⟩,hi⟩
  · exact close_limit hj (fun i => (hz i).Jgrade hs) (fun i j => by rw [hJ];exact h₁ i j)
  · exact close_limit hw (fun i => (hz i).Wgrade hs) (fun i j => by rw [hW];exact h₂ i j)

end CriticalFeedback.Dilation
