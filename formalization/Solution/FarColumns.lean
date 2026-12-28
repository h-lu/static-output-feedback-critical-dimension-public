module

public import Solution.OutsideNodes

/-! # Limits of the two columns as the absolute displacement tends to infinity -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback
variable {ι : Type} {l : Filter ι} {a : ℕ} {f : ι → RPoly} {p : RPoly}

theorem Converges.eval_at (h : Converges l a f p) (t : ℝ) :
    Tendsto (fun i => (f i).eval t) l (𝓝 (p.eval t)) :=
  h.linear { toFun := Polynomial.eval t
             map_add' := fun _ _ => eval_add
             map_smul' := fun _ _ => by rw [smul_eq_C_mul,eval_mul,eval_C];rfl }

namespace Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ}

@[expose] def far (d : Size) : Filter (Family d) :=
  comap (fun y : Family d => |y.γ|) atTop

theorem far_tendsto (d : Size) : Tendsto (fun y : Family d => |y.γ|) (far d) atTop := tendsto_comap

theorem far_uniform {P : Family d → Prop} (h : ∀ᶠ y in far d, P y) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : Family d, M ≤ |y.γ| → P y := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨max B 1,by positivity,fun y hy => hB _ ((le_max_left _ _).trans hy) y rfl⟩

@[expose] def Family.small (y : Family d) := smallPoly d y.b y.c
@[expose] def Family.main (y : Family d) := if d.e = 1 then y.b else y.c
@[expose] def nodeFactor (d : Size) (t : ℝ) := if d.e = 1 then -t else -1

theorem Family.small_grade (y : Family d) : grade (ell d) y.small := by
  unfold small smallPoly
  split
  · exact y.grades.2.1
  exact y.grades.1

theorem small_limit (hd : d.valid) (hm : d.moving) :
    Converges (far d) (ell d) (fun y => y.small) 0 := by
  obtain ⟨B,hB,h⟩ := outsideNodes d hd hm
  obtain ⟨A,hA,ha⟩ := parity_bound hd hm
  have ht : Tendsto (fun y : Family d => coeffNorm y.small) (far d) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((far_tendsto d).const_div_atTop (B*A)) (Eventually.of_forall fun _ => coeffNorm_nonneg _)
    filter_upwards [(far_tendsto d).eventually (eventually_gt_atTop 0)] with y hy
    exact (le_div_iff₀' hy).mpr ((h _ _ y.lim _ _ _ y.col).2.trans
      (mul_le_mul_of_nonneg_left (ha _ _ y.lim).2.1 hB.le))
  exact ⟨by simp,Eventually.of_forall fun y => grade_nat.mp y.small_grade,
    coeffs_of_close ht fun y => by rw [sub_zero]⟩

theorem Family.main_eq (y : Family d) :
    y.main = Q d - (if d.e = 1 then 1 else X)*y.small := by
  have h := y.linear
  unfold main small smallPoly
  split
  next ho =>
    rw [ite_eq_left ho] at h
    rw [one_mul,← h,add_sub_cancel_right]
  next ho =>
    rw [ite_eq_right ho] at h
    rw [← h,add_sub_cancel_right]

theorem main_limit (hd : d.valid) (hm : d.moving) :
    Converges (far d) (ell d+1) (fun y => y.main) (Q d) := by
  have hp : grade (ell d) (Q d) := grade_nat.mpr (by rw [(node_degrees hd hm).2.2];omega)
  have hc := (CoeffTendsto.const (far d) (Q d)).sub
    ((CoeffTendsto.const _ (if d.e = 1 then 1 else X)).mul (small_limit hd hm).coeffs)
  rw [mul_zero,sub_zero] at hc
  refine ⟨(grade_nat.mp hp).trans (Nat.le_succ _),?_,
    hc.congr (Eventually.of_forall fun y => y.main_eq.symm)⟩
  refine Eventually.of_forall fun y => grade_nat.mp ?_
  unfold Family.main
  split
  · exact y.grades.1.mono (by omega)
  exact y.grades.2.1.mono (by omega)

theorem nodes.exhaust (hw : nodes d w) (hd : d.valid) (hm : d.moving) {t : ℝ}
    (he : (E d).eval t = 0) : ∃ i, t = w i := by
  by_contra! hn
  exact hw.E_off hd hm hn he

theorem Family.product (y : Family d) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (i : Fin (ell d)) :
    y.main.eval (w i) * y.small.eval (w i) = nodeFactor d (w i) * (y.e.eval (w i))^2 := by
  have h := y.node hd hm hw i
  unfold main small smallPoly nodeFactor
  by_cases ho : d.e = 1
  · simp only [ite_eq_left ho] at h ⊢
    exact h.1
  simp only [ite_eq_right ho] at h ⊢
  rw [mul_comm,h.1,neg_one_mul]

theorem Family.node_line (y : Family d) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (i : Fin (ell d)) (j : Fin (layout d).n) :
    y.main.eval (w i) * (y.z.v.S j).eval (w i) =
      (if d.e = 1 then 1 else -1) * y.e.eval (w i) * (y.z.v.R j).eval (w i) := by
  have ht := y.lim.node_det hd hm (reducedForms d hd hm _ _ y.lim).2.2.1 hw i
  have h := y.col.2.2.2
  unfold main
  by_cases ho : d.e = 1
  · rw [ite_eq_left ho] at h
    specialize ht y.z.v.Dstar (unitV j)
    rw [h.2.2.1,h.2.2.2.1,applyV_unitV,applyV_unitV,sub_eq_zero] at ht
    rw [ite_eq_left ho,ite_eq_left ho,one_mul,ht]
  rw [ite_eq_right ho] at h
  specialize ht y.z.v.Cstar (unitV j)
  rw [h.1,h.2.1,eval_neg,applyV_unitV,applyV_unitV,sub_eq_zero] at ht
  rw [ite_eq_right ho,ite_eq_right ho,neg_one_mul,ht]

end Dilation.Move
end CriticalFeedback
