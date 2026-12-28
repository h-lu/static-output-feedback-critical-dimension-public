module

public import Solution.LastRowValues

/-! # The retained degrees and identities at the last limit -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℕ → ℝ} {a : ℕ → SecondData (layout d)} {z : LastData (layout d)}

theorem lastAlong.next_grade (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) :
    grade ((ell d:ℤ)-3) (applyV z.Z z.Bnext) := by
  obtain ⟨_,hf,_,_,hb,_,_,hZ⟩ := h
  apply grade.limit (hZ.apply (hb.deriv (nB (layout d)+1))).coeffs
  refine Eventually.of_forall fun i => ?_
  rw [deriv_scale,deriv_succ,scaleV_applyV,applyV_scaleV]
  exact (((deletedCovector d hd hm _ _ (hf i).2).2.2.1).scale _).scale _

theorem lastAlong.end_grade (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) :
    (d.typeO → grade ((ell d:ℤ)-3) (applyV z.Z (Y₀ d z))) ∧
    (d.e = 0 → grade ((ell d:ℤ)-yDef d-1+xDef d) (applyV z.Z (Y₀ d z))) := by
  have ht := (h.2.2.2.2.2.2.2.apply h.end_limit).coeffs
  constructor
  · intro ho
    apply grade.limit ht
    refine Eventually.of_forall fun i => ?_
    rw [endRow,ite_eq_left ho.1,scaleV_applyV]
    exact ((deletedCovector d hd hm _ _ (h.2.1 i).2).2.2.2.1 ho).2.2.2.scale _
  intro he
  apply grade.limit ht
  refine Eventually.of_forall fun i => ?_
  rw [endRow,ite_eq_right (show d.e ≠ 1 by omega),scaleV_applyV]
  exact ((deletedCovector d hd hm _ _ (h.2.1 i).2).2.2.2.2 he).2.2.scale _

theorem lastValues : LastValues := by
  intro d hd hm z hz
  obtain ⟨γ,a,h⟩ := hz
  have hp := h.prior_eq hd hm
  have hk := h.B_kills hd hm
  have hl := h.end_grade hd hm
  refine ⟨h.isometry hd hm,h.2.2.1.grade,h.2.2.2.1.grade,?_,hk,h.end_eq hd hm,hk _ le_rfl,
    h.B_eq hd hm,hp,?_,?_,h.next_grade hd hm,hl⟩
  · exact h.2.2.2.2.1.graded fun i =>
      (endpoints d hd hm _ _ _ (h.2.1 i).2).2.2.2.1.2.1.scale _
  · intro he
    rw [he,applyV_comm,applyV_zero] at hp
    exact (node_degrees hd hm).1.ne_zero hp.symm
  exact h.2.2.2.2.2.2.2.graded fun i =>
    (deletedCovector d hd hm _ _ (h.2.1 i).2).2.1.scale _

end CriticalFeedback.Dilation.Move
