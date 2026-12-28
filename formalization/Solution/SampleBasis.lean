module

public import Solution.PerturbSamples

/-! # An invertible column operation on the generating rows -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {n a b : ℕ} {H : Generators n} {Y : Vec n} {q : ℝ}

@[expose] def rightRow (T : Mat ℝ n n) (Y : Vec n) : Vec n := Y ᵥ* T.map C
@[expose] def rightPair (T : Mat ℝ n n) (H : Generators n) : Generators n :=
  ⟨rightRow T H.F,rightRow T H.G⟩

theorem gradeV.rightRow (h : gradeV a Y) (T : Mat ℝ n n) :
    gradeV a (Dilation.rightRow T Y) := by
  intro j
  simp only [Dilation.rightRow,vecMul,dotProduct,Matrix.map_apply]
  apply grade.sum
  intro i _
  rw [mul_comm]
  exact (h i).scale _

theorem right_coefficients (T : Mat ℝ n n) (Y : Vec n) (d : ℕ) :
    coefficients d (rightRow T Y) = coefficients d Y * T := by
  ext i j
  simp only [coefficients,rightRow,vecMul,dotProduct,of_apply,Matrix.mul_apply,
    Matrix.map_apply,finsetSum_coeff,coeff_mul_C]

theorem right_const (T : Mat ℝ n n) (v : Fin n → ℝ) :
    rightRow T (constV v) = constV (v ᵥ* T) := by
  funext j
  simp only [rightRow,constV,Function.comp_apply,vecMul,dotProduct,Matrix.map_apply,map_sum,map_mul]

theorem paired.right (h : paired a b H) {T : Mat ℝ n n} (ht : T.det ≠ 0) :
    paired a b (rightPair T H) := by
  refine ⟨h.1.rightRow _,h.2.1.rightRow _,?_⟩
  simp only [rightPair,right_coefficients,frame_split_stack]
  intro v hf hg
  rw [← mulVec_mulVec] at hf hg
  have hz := (frame_split_stack _ _).mp h.2.2 _ hf hg
  exact (frame_iff_injective.mp (frame_iff_det.mpr ht)) (hz.trans T.mulVec_zero.symm)

theorem step_rightRow (T : Mat ℝ n n) (q : ℝ) (Y : Vec n) (k : ℕ) :
    step q (rightRow T Y) k = rightRow T (step q Y k) := by
  funext i
  change dilHom (q^k) ((Y ᵥ* T.map C) i) = _
  simp only [vecMul,dotProduct,Matrix.map_apply,map_sum,map_mul,dilHom_C,rightRow,
    step,dil,Function.comp_apply]
  rfl

variable {s : Lists} {x : Sample s} {T : Mat ℝ s.n s.n}

theorem common_right (T : Mat ℝ s.n s.n) (q : ℝ) (H : Generators s.n) (Y : Vec s.n) :
    common s q (rightPair T H) (rightRow T Y) = common s q H Y * C T.det := by
  have he : baseMat s.f s.g 0 q (rightPair T H) (rightRow T Y) =
      baseMat s.f s.g 0 q H Y * T.map C := by
    ext i j : 1
    simp only [baseMat,of_apply,rightPair,step_rightRow,Matrix.mul_apply]
    by_cases hi : i.val < s.f
    · simp only [ite_eq_left hi];rfl
    by_cases hj : i.val < s.f+s.g
    · simp only [ite_eq_right hi,ite_eq_left hj];rfl
    · simp only [ite_eq_right hi,ite_eq_right hj];rfl
  change (baseMat s.f s.g 0 q _ _).det = _
  rw [he,det_mul,det_map_ring]
  rfl

@[expose] def Sample.right (x : Sample s) (T : Mat ℝ s.n s.n) : Sample s :=
  ⟨rightPair T x.rows,x.σ/T.det,x.α,x.β,x.J,x.W⟩

theorem sampleAt.right_apply (hx : sampleAt s q x) (ht : T.det ≠ 0) (Y : Vec s.n) :
    applyV (covector s q (Sample.right x T)) (rightRow T Y) =
      applyV (covector s q x) Y := by
  have hy := hx.1.right ht
  apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
  rw [common_apply (x := Sample.right x T) hy.1 hy.2.1,hx.apply]
  simp only [Sample.right,common_right]
  rw [mul_left_comm,mul_comm (common _ _ _ _),← map_mul,div_mul_cancel₀ _ ht]

theorem sampleAt.right (hx : sampleAt s q x) (ht : T.det ≠ 0) :
    sampleAt s q (Sample.right x T) := by
  refine ⟨hx.1.right ht,div_ne_zero hx.2.1 ht,hx.2.2.1,hx.2.2.2.1,?_⟩
  change applyV _ (step q (rightRow T x.rows.F) s.f) = _ ∧
    applyV _ (step q (rightRow T x.rows.G) s.g) = _
  rw [step_rightRow,step_rightRow,hx.right_apply ht,hx.right_apply ht]
  exact ⟨hx.J,hx.W⟩

end CriticalFeedback.Dilation
