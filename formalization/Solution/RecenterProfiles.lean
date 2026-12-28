module

public import Solution.BlockReorder

/-! # Translating both evaluation determinants to the origin -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
open Move
variable {n a b k l : ℕ} {q c : ℝ}

theorem paired.recenter {H : Generators n} (hh : paired a b H) (c : ℝ) :
    paired a b (recenter H c) := by
  have hF (v) := translate_ker (coefficients a H.F) v (-c) (Move.recenter H c).F
    (fun j => by simp [Move.recenter,col_coefficients H.F hh.1])
  have hG (v) := translate_ker (coefficients b H.G) v (-c) (Move.recenter H c).G
    (fun j => by simp [Move.recenter,col_coefficients H.G hh.2.1])
  exact ⟨(hF 0).1,(hG 0).1,(frame_split_stack _ _).mpr fun v u w =>
    (frame_split_stack _ _).mp hh.2.2 v ((hF v).2.mp u) ((hG v).2.mp w)⟩

theorem shifted_recenter (k : ℕ) (q c : ℝ) (H : Generators n) :
    (shiftedDet k q c H).comp (X+C c) = shiftedDet k q 0 (recenter H c) := by
  have he (p : RPoly) (j : ℕ) :
      (p.comp (φ q c j)).comp (X+C c) = (p.comp (X+C c)).comp (φ q 0 j) := by
    rw [comp_assoc,comp_assoc,φ,add_comp,C_comp,mul_comp,C_comp,sub_comp,
      X_comp,C_comp,add_sub_cancel_right,add_comp,X_comp,C_comp,add_comm]
    simp [φ]
  change compRingHom (X+C c) _ = _
  rw [shiftedDet,RingHom.map_det,RingHom.mapMatrix_apply,shiftedDet]
  congr 1
  ext i j : 1
  simp only [Matrix.map_apply,of_apply,recenter]
  split <;> exact he _ _

theorem prefix_recenter (h : k+l=n) (q c : ℝ) (H : Generators n) :
    prefixPoly k l q 0 (recenter H c) = (prefixPoly k l q c H).comp (X+C c) := by
  rw [prefixPoly,← shifted_recenter,shifted_eq q c H h,prefix_eq q c H h,
    mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,map_zero,sub_zero,
    mul_divByMonic_cancel_left _ (monic_X_pow _)]

end CriticalFeedback.Dilation
