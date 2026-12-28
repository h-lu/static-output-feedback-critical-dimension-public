module

public import Solution.ColumnDeterminant

/-! # Nonvanishing of both normalization factors -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {u : Bool} {z : SecondData (layout d)}

theorem second.endpoint_zero (h : second d γ u z) (hd : d.valid) (hm : d.moving)
    {Y : Vec (layout d).n} {k : ℕ} (ht : atRow z.v Y k)
    (hr : applyV z.v.R (deriv Y k) = 0) (hs : applyV z.v.S (deriv Y k) = 0) : Y = 0 := by
  obtain ⟨_,_,_,_,hk,_⟩ := endpoints d hd hm _ _ _ h
  exact h.killed hd hm ht ((hk _ _ ht).next ⟨hr,hs⟩)

theorem second.alpha_ne (h : second d γ true z) (hd : d.valid) (hm : d.moving) : z.v.α ≠ 0 := by
  intro hα
  obtain ⟨ha,hb,ha',hb'⟩ := h.AB hd hm
  rw [hα,map_zero,zero_mul] at ha hb
  obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := endpoints d hd hm _ _ _ h
  exact (hn rfl).1.elim (fun hi => hi (h.endpoint_zero hd hm (atA _) ha ha'))
    (fun hi => hi (h.endpoint_zero hd hm (atB _) hb' hb))

theorem second.W_zero (h : second d γ u z) (hd : d.valid) (hm : d.moving)
    (ha : z.v.α ≠ 0) : z.W₀ = 0 := by
  obtain ⟨_,_,ht⟩ := h.forms hd hm
  exact ht.W_zero hd hm ha

theorem survivingScales : SurvivingScales := by
  intro d hd hm γ z h
  have ha := h.alpha_ne hd hm
  have hw := h.W_zero hd hm ha
  obtain ⟨b,c,e,hc⟩ := h.columns hd hm
  refine ⟨ha,hw,⟨b,c,e,hc⟩,?_⟩
  intro hβ
  obtain ⟨rfl,rfl,rfl⟩ := hc.zero h hd hm hw hβ
  obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := endpoints d hd hm _ _ _ h
  obtain ⟨_,_,_,hc⟩ := hc
  split at hc <;> simp only [mul_zero,neg_zero] at hc
  all_goals
    exact (hn rfl).2.elim (fun hi => hi (h.endpoint_zero hd hm (atC _) hc.1 hc.2.1))
      (fun hi => hi (h.endpoint_zero hd hm (atD _) hc.2.2.1 hc.2.2.2.1))

theorem second.unitScalars (h : second d γ false z) : z.v.α = 1 ∧ z.v.β = 1 := by
  obtain ⟨q,a,_,ha,hv,_⟩ := h
  have he (i) : (a i).v.α = 1 ∧ (a i).v.β = 1 := by
    obtain ⟨_,x,_,hp,hl,_⟩ := ha i
    have hg (j) : (x j).α = 1 ∧ (x j).β = 1 := (hp j).2
    exact ⟨tendsto_nhds_unique hl.2.2.1 (tendsto_const_nhds.congr'
      (Eventually.of_forall fun j => (hg j).1.symm)),
      tendsto_nhds_unique hl.2.2.2 (tendsto_const_nhds.congr'
        (Eventually.of_forall fun j => (hg j).2.symm))⟩
  exact ⟨tendsto_nhds_unique hv.2.2.1 (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (he i).1.symm)),
    tendsto_nhds_unique hv.2.2.2 (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (he i).2.symm))⟩

end CriticalFeedback.Dilation.Move
