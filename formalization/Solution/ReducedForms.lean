module

public import Solution.Rescale

/-! # Reduced equations and insertions after the two evaluations are normalized -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ} {Y Z : Vec n} {p : RPoly}

theorem insert_scaleM (A : Form n) (Y : Vec n) (p : RPoly) :
    insertV (scaleM p A) Y = scaleV p (insertV A Y) := by
  rw [insertV,show scaleM p A = p • A from rfl,vecMul_smul]
  rfl

theorem scaleV_cancel (hp : p ≠ 0) (he : scaleV p Y = scaleV p Z) : Y = Z :=
  funext fun i => mul_left_cancel₀ hp (congrFun he i)

namespace Move

theorem reducedForms : ReducedForms := by
  intro d hd hm γ z h
  obtain ⟨ha,hb⟩ := h.unitScalars
  have hw := h.W_zero hd hm (by rw [ha];exact one_ne_zero)
  obtain ⟨he,hv⟩ := h.reduced hd hm hw
  obtain ⟨hr,hs,hr',hs'⟩ := h.AB hd hm
  rw [ha,map_one,one_mul] at hr hs
  refine ⟨ha,hb,hw,h.columns hd hm,he,hv,hr,hs,hr',hs',?_,?_⟩
  · apply scaleV_cancel (node_degrees hd hm).1.ne_zero
    rw [← insert_scaleM,he,insert_scaleM,insert_wedge,hr,hr',scaleV_zero,sub_zero,scaleV_comm]
  apply scaleV_cancel (node_degrees hd hm).1.ne_zero
  rw [← insert_scaleM,he,insert_scaleM,insert_wedge,hs,hs',scaleV_zero,zero_sub]
  funext i
  simp only [scaleV,Pi.neg_apply,map_neg]
  ring

end Move
end CriticalFeedback.Dilation
