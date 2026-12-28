module

public import Solution.ScaledCompact
public import Solution.ChartBounds

/-! # Compactness and the two alternatives for each fixed small positive node scale -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}

theorem near_lam {δ : ℝ} (hδ : 0 < δ) {l : ℕ → ℝ}
    (h : Tendsto l atTop (𝓝[≠] (-1:ℝ))) : ∀ᶠ i in atTop, |l i+1| < δ := by
  have ht := ((tendsto_nhds_of_tendsto_nhdsWithin h).add_const 1).abs
  rw [neg_add_cancel,abs_zero] at ht
  exact ht.eventually (gt_mem_nhds hδ)

theorem fixedScale : FixedScale := by
  intro a e M y χ ha hg hm hr
  obtain ⟨δ,B,hδ,hδ',hB,h⟩ := bounds a e M y χ ha hg hm hr
  obtain ⟨c,_,hc,_,hu⟩ := uniformCore a e ha hg
  have ht : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
  filter_upwards [eventually_mem_nhdsWithin,ht] with ρ hp hρ
  change 0 < ρ at hp
  refine ⟨?_,fun l hl => ⟨hl.core,hl.unit,hl.nonnegative,hl.zero ha,hl.recovered ha hg⟩⟩
  intro L V hl hv
  let f i := normalize a e (L i) (V i)
  let R := ρ^e.g * (c * ρ^(e.g+4*e.ℓ+4))
  have hR : 0 < R := by unfold R;positivity
  have hb : ∀ᶠ i in atTop,
      0 < (V i).normN a e (L i) ∧ (f i).bounded a e B (B/R) := by
    filter_upwards [near_lam hδ hl,near_lam (show (0:ℝ) < 1/2 by norm_num) hl] with i hi hi'
    obtain ⟨_,_,hn,hs,hπ,hβ⟩ := h ρ (L i) hp hρ hi (V i) (hv i).2
    have hd := (hu (L i) hi' (V i).core (hv i).2.1).2.2.2.2.2 ρ hp (hρ.trans hδ')
    exact ⟨hn,normalized_bounded (hv i).2 hn hπ hβ
      ((mul_le_mul_of_nonneg_left hd (pow_nonneg hp.le e.g)).trans hs) hR⟩
  obtain ⟨φ,z,hφ,hz⟩ := compact_scaled_tail hB (hb.mono fun _ hi => hi.2)
  exact ⟨φ,z,hφ,hl.comp hφ.tendsto_atTop,fun i => hv (φ i),
    hφ.tendsto_atTop.eventually (hb.mono fun _ hi => hi.1),hz⟩

end CriticalFeedback.Reflection
