module

public import Solution.DisplacementBound
public import Support.Construction

/-! # Choosing the displacement outside all bad values and the dilation near reflection -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical
namespace CriticalFeedback.Dilation
variable {d : Size} {q : ℝ}

theorem validQ.multiplier (h : validQ q) (d : Size) : validQ (Dilation.multiplier d q) := by
  unfold Dilation.multiplier Move.theta
  split_ifs <;> first | exact h | exact h.inv

theorem multiplier_limit (d : Size) : Tendsto (multiplier d) (𝓝 (-1)) (𝓝 (-1)) := by
  unfold multiplier Move.theta
  by_cases hc : d.centered
  · simp only [ite_eq_left hc];exact tendsto_id
  simp only [ite_eq_right hc]
  by_cases he : d.e = 0 ∧ d.a ≤ d.b
  · simp only [ite_eq_left he]
    simpa using (tendsto_id : Tendsto (fun q : ℝ => q) (𝓝 (-1)) (𝓝 (-1))).inv₀ (by norm_num)
  simp only [ite_eq_right he]
  exact tendsto_id

theorem offset_limit (d : Size) (γ : ℝ) : Tendsto (offset d γ) (𝓝 (-1)) (𝓝 0) := by
  unfold offset Move.center δ
  by_cases hc : d.centered
  · simp only [ite_eq_left hc];exact tendsto_const_nhds
  simp only [ite_eq_right hc]
  have ht := (((tendsto_id : Tendsto (fun q : ℝ => q) (𝓝 (-1)) (𝓝 (-1))).pow 2).sub_const 1).const_mul γ
  norm_num at ht
  exact ht

theorem moving_avoid (hd : d.valid) (hm : d.moving) {γ : ℝ} (h : ¬Move.bad d γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q, validQ q → |q+1| < ρ →
      ¬ adjacent d (Move.theta d q) (Move.center γ q) := by
  have ht : ∀ᶠ q in 𝓝 (-1:ℝ), validQ q → ¬ adjacent d (Move.theta d q) (Move.center γ q) := by
    by_contra hh
    have hq := not_eventually.mp hh
    simp only [not_imp,not_not] at hq
    obtain ⟨q,hq,he⟩ := frequently_iff_seq_forall.mp hq
    exact h ⟨q,hq,fun i => ⟨(he i).1,Move.changeLists d hd hm _ _ (he i).1 (he i).2⟩⟩
  obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨ρ,hρ,fun q hq hq' => hr (by simpa only [Real.dist_eq,sub_neg_eq_add] using hq') hq⟩

theorem avoidAdjacent : AvoidAdjacent := by
  intro d hd
  by_cases hc : d.centered
  · obtain ⟨ρ,hρ,h⟩ := Centered.centeredExclusion d hd.1 hc
    refine ⟨1,zero_lt_one,fun γ _ => ⟨ρ,hρ,fun q hq hq' => ⟨hq.multiplier d,?_⟩⟩⟩
    simpa only [multiplier,offset,ite_eq_left hc] using h q hq hq'
  have hm := hd.2.resolve_left hc
  obtain ⟨B,hB,h⟩ := Move.displacementBound d hd.1 hm
  refine ⟨B,hB,fun γ hg => ?_⟩
  obtain ⟨ρ,hρ,hr⟩ := moving_avoid hd.1 hm (γ := γ) (fun hb => hg.not_ge (h _ hb))
  refine ⟨ρ,hρ,fun q hq hq' => ⟨hq.multiplier d,?_⟩⟩
  simpa only [multiplier,offset,ite_eq_right hc] using hr _ hq hq'

end CriticalFeedback.Dilation
