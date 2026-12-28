module

public import Solution.LastExtraction

/-! # Limiting evaluations after reciprocal row scalings -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ} {c : ℝ}

theorem apply_reciprocal (hc : c ≠ 0) (U Y : Vec n) :
    applyV (scaleV (C c⁻¹) U) (scaleV (C c) Y) = applyV U Y := by
  rw [scaleV_applyV,applyV_scaleV,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]

namespace Move
variable {d : Size} {γ : ℕ → ℝ} {a : ℕ → SecondData (layout d)} {z : LastData (layout d)}

theorem moving_cases (hm : d.moving) : d.typeO ∨ d.e = 0 :=
  hm.imp_right (fun h => h.elim And.left And.left)

@[expose] def endRow (d : Size) (v : Values (layout d)) :=
  if d.e = 1 then v.Dstar else v.Cstar

@[expose] def priorRow (d : Size) (v : Values (layout d)) :=
  if d.e = 1 then v.Cprev else v.Dprev

theorem lastAlong.end_limit (h : lastAlong d γ a z) :
    vlim (layout d).dG (fun i => endRow d (a i).v) (Y₀ d z) := by
  obtain ⟨_,_,_,_,_,hc,he,_⟩ := h
  by_cases ho : d.e = 1
  · simp only [ite_eq_left ho,map_one,scaleV_one] at he
    simp only [endRow,Y₀,ite_eq_left ho]
    exact he.deriv _
  simp only [ite_eq_right ho,map_one,scaleV_one] at hc
  simp only [endRow,Y₀,ite_eq_right ho]
  exact hc.deriv _

theorem lastAlong.prior_limit (h : lastAlong d γ a z) :
    vlim (layout d).dG (fun i => scaleV (C (γ i)) (priorRow d (a i).v)) (previous d z) := by
  obtain ⟨_,_,_,_,_,hc,he,_⟩ := h
  by_cases ho : d.e = 1
  · simp only [ite_eq_left ho] at hc
    simp only [priorRow,previous,ite_eq_left ho]
    exact (hc.deriv _).congr fun i => deriv_scale _ _ _
  simp only [ite_eq_right ho] at he
  simp only [priorRow,previous,ite_eq_right ho]
  exact (he.deriv _).congr fun i => deriv_scale _ _ _

theorem Family.main_apply (y : Family d) : applyV y.z.v.R (endRow d y.z.v) = y.main := by
  have h := y.col.2.2.2
  unfold endRow main
  split
  next ho =>
    rw [ite_eq_left ho] at h
    exact h.2.2.1
  next ho =>
    rw [ite_eq_right ho] at h
    exact h.1

theorem lastAlong.end_eq (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) :
    applyV z.R (Y₀ d z) = Q d := by
  choose b c e hc using fun i => (h.2.1 i).2.columns hd hm
  let y (i : ℕ) : Family d := ⟨γ i,a i,b i,c i,e i,(h.2.1 i).2,hc i⟩
  have hy : Tendsto y atTop (far d) := tendsto_comap_iff.mpr h.1
  exact (h.2.2.1.apply h.end_limit).coeffs.unique ((main_limit hd hm).coeffs.along hy)
    (Eventually.of_forall fun i => (y i).main_apply)

theorem lastAlong.prior_eq (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) :
    applyV z.Z (previous d z) = E d := by
  apply (h.2.2.2.2.2.2.2.apply h.prior_limit).coeffs.unique (CoeffTendsto.const _ _)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [apply_reciprocal (h.2.1 i).1,priorRow]
  obtain ⟨_,_,_,hO,hM⟩ := deletedCovector d hd hm _ _ (h.2.1 i).2
  rcases moving_cases hm with ho|he
  · rw [ite_eq_left ho.1]
    exact (hO ho).2.1
  rw [ite_eq_right (show d.e ≠ 1 by omega)]
  exact (hM he).1

theorem lastAlong.B_kills (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving)
    (j : ℕ) (hj : j ≤ nB (layout d)) : applyV z.R (deriv z.B j) = 0 := by
  apply apply_zero_limit h.2.2.1 (h.2.2.2.2.1.deriv j)
  intro i
  rw [deriv_scale,applyV_scaleV]
  apply mul_eq_zero_of_right
  rcases hj.eq_or_lt with rfl|hj
  · exact (reducedForms d hd hm _ _ (h.2.1 i).2).2.2.2.2.2.2.2.2.2.1
  exact ((endpoints d hd hm _ _ _ (h.2.1 i).2).2.2.2.2.1 _ _ (atB _) j hj).1

theorem lastAlong.B_eq (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) :
    applyV z.S z.Bstar = E d := by
  apply (h.2.2.2.1.apply (h.2.2.2.2.1.deriv (nB (layout d)))).coeffs.unique (CoeffTendsto.const _ _)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [deriv_scale,applyV_comm,apply_reciprocal (h.2.1 i).1,applyV_comm]
  exact (reducedForms d hd hm _ _ (h.2.1 i).2).2.2.2.2.2.2.2.1

end Move
end CriticalFeedback.Dilation
