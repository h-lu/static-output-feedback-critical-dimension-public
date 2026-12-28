module

public import Solution.MatrixFractions

/-! # Transporting the moving shift equation back to the pivot chart -/

public section
noncomputable section
open Matrix Polynomial Filter
namespace CriticalFeedback.Dilation
open Bridge
variable {s : ℕ} {U Y : TwinFrame s} {q c : ℝ} {f : RF →+* RF}

theorem diag_map (hf : ∀ x : ℝ, f (algebraMap ℝ RF x) = algebraMap ℝ RF x) (s : ℕ) :
    (diagSign s).map f = diagSign s := by
  apply Matrix.ext
  intro i j
  simp only [diagSign,Matrix.map_apply,diagonal_apply,apply_ite f,hf,map_zero]

theorem subdiags_map (f : RF →+* RF) (s p : ℕ) :
    (subdiags s p).map f = subdiags s p := by
  apply Matrix.ext
  intro i j
  simp only [subdiags,Matrix.map_apply,of_apply,apply_ite f,map_zero,map_one]

theorem unadjust_map (hf : ∀ x : ℝ, f (algebraMap ℝ RF x) = algebraMap ℝ RF x) (Y : TwinFrame s) :
    unadjust (f t) ((adjust Y).map f) = Y.map f := by
  have he := congrArg (fun B : TwinFrame s => B.map f) (unadjust_adjust Y)
  simp only [unadjust,map_stack,Matrix.map_add _ (map_add f),Matrix.map_mul,
    diag_map hf,map_scalar,subdiags_map] at he
  exact he

theorem unadjust_mul (a : RF) (U : TwinFrame s) (D : Mat RF s s) :
    unadjust a (U * D) = unadjust a U * D := by
  rw [unadjust_eq,unadjust_eq,Matrix.mul_assoc]

theorem unadjust_inj (a : RF) : Function.Injective (unadjust (s := s) a) := by
  intro U V h
  have hx : upper U = upper V := by simpa [unadjust] using congrArg upper h
  have hz := congrArg lower h
  simp only [unadjust,lower_stack,hx,add_left_inj] at hz
  have he := congrArg (fun B => diagSign s * B) hz
  simp only [← Matrix.mul_assoc,sign_involution,Matrix.one_mul] at he
  exact blocks_ext hx he

theorem adjust_mul (Y : TwinFrame s) (D : Mat RF s s) :
    adjust (Y*D) = adjust Y * D := by
  apply unadjust_inj t
  rw [unadjust_mul,unadjust_adjust,unadjust_adjust]

theorem mixed_mul (U : TwinFrame s) (D : Mat RF s s) :
    mixedShift (U*D) = mixedShift U * D := by
  simp only [mixedShift,upper_mul,lower_mul,stack_mul,Matrix.mul_assoc]

@[expose] def Transport (f : RF →+* RF) (Y : TwinFrame s) :=
  spanCols (mixedShift (adjust Y)) ≤ spanCols ((adjust Y).map f)

theorem Transport.basis (h : Transport f Y) (he : spanCols U = spanCols Y) : Transport f U := by
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp he.le
  obtain ⟨E,hE⟩ := spanCols_le_iff_mul.mp he.ge
  obtain ⟨B,hB⟩ := spanCols_le_iff_mul.mp h
  refine spanCols_le_iff_mul.mpr ⟨E.map f * B * D,?_⟩
  calc
    mixedShift (adjust U) = mixedShift (adjust Y) * D := by rw [hD,adjust_mul,mixed_mul]
    _ = ((adjust Y).map f * B) * D := by rw [hB]
    _ = _ := by rw [hE,adjust_mul,Matrix.map_mul];simp only [Matrix.mul_assoc]

theorem Transport.chart (h : Transport f Y)
    (hf : ∀ x : ℝ, f (algebraMap ℝ RF x) = algebraMap ℝ RF x) {r}
    (hr : Y.submatrix r id = 1) :
    mixedShift (adjust Y) = (adjust Y).map f *
      (unadjust (f t) (mixedShift (adjust Y))).submatrix r id := by
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp h
  rw [hD,unadjust_mul,unadjust_map hf,submatrix_mul _ _ r id id Function.bijective_id,
    submatrix_id_id,map_rows f hr,Matrix.one_mul]

theorem omega_adjust (s : ℕ) (q c : ℝ) (G : Graph) :
    adjust (omegaGraph s q c G) = stack (1 : Mat RF s s) (hankel s (fun j => G.b (j+1)) q c) := by
  rw [adjust,omegaGraph,upper_stack,lower_stack,Matrix.mul_one,shortA,add_sub_cancel_right,
    ← Matrix.mul_assoc,sign_involution,Matrix.one_mul]

theorem omega_transport (s : ℕ) (hq : validQ q) (c : ℝ) (G : Graph) :
    Transport (twisted hq.1.ne c 1) (omegaGraph s q c G) := by
  apply spanCols_le_iff_mul.mpr
  refine ⟨(shift s)ᵀ,?_⟩
  have he := (hankelShift s (fun j => G.b (j+1)) q c hq).1
  rw [twist_eq hq.1.ne] at he
  rw [omega_adjust,mixedShift,upper_stack,lower_stack,he,map_stack,stack_mul,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul,Matrix.mul_one]

end CriticalFeedback.Dilation
