module

public import Solution.MiddleCoords

/-! # Inverting the change of coordinates and rotating the reflected plane -/

public section
noncomputable section
open Matrix
namespace CriticalFeedback.Dilation
open Bridge
variable {s : ℕ}

theorem sign_involution (s : ℕ) : diagSign s * diagSign s = 1 := by
  rw [diagSign,diagonal_mul_diagonal]
  exact (congrArg Matrix.diagonal (funext fun i : Fin s => sg_sq i.val)).trans diagonal_one

@[expose] def unadjust (a : RF) (U : TwinFrame s) : TwinFrame s :=
  stack (upper U) (diagSign s * lower U + a • (subdiags s 1 * upper U))

@[expose] def changeBack (s : ℕ) (a : RF) : Mat RF (s+s) (s+s) :=
  stack (beside (1 : Mat RF s s) (0 : Mat RF s s))
    (beside (a • subdiags s 1) (diagSign s))

theorem unadjust_eq (a : RF) (U : TwinFrame s) : unadjust a U = changeBack s a * U := by
  rw [unadjust,changeBack,stack_mul,beside_mul_basis,beside_mul_basis,
    Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.smul_mul,add_comm]

theorem unadjust_adjust (Y : TwinFrame s) : unadjust t (adjust Y) = Y := by
  simp only [unadjust,adjust,upper_stack,lower_stack,← Matrix.mul_assoc,sign_involution,
    Matrix.one_mul,sub_add_cancel,stack_upper_lower]

theorem adjust_frame {Y : TwinFrame s} (hy : Frame Y) : Frame (adjust Y) := by
  have ht := rank_mul_le_right (changeBack s t) (adjust Y)
  rw [← unadjust_eq,unadjust_adjust] at ht
  exact le_antisymm (rank_le_width _) (hy.symm.le.trans ht)

theorem unadjust_span {U V : TwinFrame s} (h : spanCols U = spanCols V) (a : RF) :
    spanCols (unadjust a U) = spanCols (unadjust a V) := by
  rw [unadjust_eq,unadjust_eq]
  apply le_antisymm
  · obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp h.le
    rw [hD,← Matrix.mul_assoc]
    exact spanCols_mul_le _ _
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp h.ge
  rw [hD,← Matrix.mul_assoc]
  exact spanCols_mul_le _ _

theorem rotate_mul (Y : TwinFrame s) (D : Mat RF s s) :
    rotate (Y*D) = rotate Y * D.map flipHom := by
  simp only [rotate,flip_as_hom,lower_mul,upper_mul,Matrix.map_mul,stack_mul,Matrix.neg_mul]

theorem rotate_span {Y Z : TwinFrame s} (h : spanCols Y = spanCols Z) :
    spanCols (rotate Y) = spanCols (rotate Z) := by
  apply le_antisymm
  · obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp h.le
    rw [hD,rotate_mul]
    exact spanCols_mul_le _ _
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp h.ge
  rw [hD,rotate_mul]
  exact spanCols_mul_le _ _

theorem rotated_block {Y : TwinFrame s} {u v : RFVec s}
    (he : Y *ᵥ u = rotate Y *ᵥ v) :
    upper Y *ᵥ u = -((lower Y).map flipHom *ᵥ v) ∧
    lower Y *ᵥ u = (upper Y).map flipHom *ᵥ v := by
  have ht : upper Y *ᵥ u = upper (rotate Y) *ᵥ v := funext fun i => congrFun he (Fin.castAdd s i)
  have hb : lower Y *ᵥ u = lower (rotate Y) *ᵥ v := funext fun i => congrFun he (Fin.natAdd s i)
  simpa only [rotate,upper_stack,lower_stack,flip_as_hom,neg_mulVec] using And.intro ht hb

end CriticalFeedback.Dilation
