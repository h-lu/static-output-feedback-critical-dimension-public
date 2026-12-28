module

public import Solution.HighEstimate

/-! # Disappearance of the coefficients strictly above the final grade -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Scaled}

theorem reflected_scale_bound (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hr : Rule a M y χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ V : Chart, V.ok a e y χ r (-1) →
      0 < V.normN a e (-1) ∧ r^e.g*V.core.T e a (-1) r ≤ B*V.normN a e (-1) := by
  obtain ⟨δ,B,hδ,_,hB,h⟩ := bounds a e M y χ ha hg hm hr
  refine ⟨B,hB,?_⟩
  have hρ : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
  filter_upwards [eventually_mem_nhdsWithin,hρ] with r hp ht
  intro V hV
  have hh := h r (-1) hp ht (by simpa using hδ) V hV
  exact ⟨hh.2.2.1,hh.2.2.2.1⟩

theorem normalize_high (a : ℕ) (e : Grades) (lam : ℝ) (V : Chart) (j : ℕ) :
    (normalize a e lam V).u.coeff (e.s₀+j) = V.high a e lam j / V.normN a e lam := by
  simp only [normalize,coeff_C_mul,Chart.high,div_eq_mul_inv]
  rw [mul_comm]

theorem higher_vanish (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hr : Rule a M y χ)
    (ht : Tendsto ρ atTop (𝓝[>] 0)) (hv : ∀ i, 0 < ρ i ∧ fromFirst a e y χ (ρ i) (v i))
    (j : ℕ) (hj : e.g+1 < j) :
    Tendsto (fun i => (v i).u.coeff (e.s₀+j)) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := reflected_scale_bound ha hg hm hr
  obtain ⟨D,hD,he⟩ := high_estimate ha hg hm hr (k := e.g+1) (j := j-1) le_rfl (by omega)
  have hl := (tendsto_nhds_of_tendsto_nhdsWithin ht).const_mul (B*D)
  rw [mul_zero] at hl
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hl
  filter_upwards [ht.eventually h,ht.eventually he] with i hi hi'
  obtain ⟨hp,hv'⟩ := hv i
  rcases hv'.nonnegative.eq_or_lt with hz|hn
  · have hd := hv'.zero ha hz.symm
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)),abs_zero]
    positivity
  let V := recover a e (v i)
  obtain ⟨hV,hq⟩ := hv'.recovered ha hg hn
  have hb := hi' V hV
  obtain ⟨hn',hs⟩ := hi V hV
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j),pow_succ] at hb
  rw [← hq,normalize_high,abs_div]
  change |V.high a e (-1) j| / |V.normN a e (-1)| ≤ _
  rw [abs_of_pos hn',div_le_iff₀ hn']
  calc
    _ ≤ _ := hb
    _ = D*ρ i*((ρ i)^e.g*V.core.T e a (-1) (ρ i)) := by ring
    _ ≤ D*ρ i*(B*V.normN a e (-1)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end CriticalFeedback.Reflection
