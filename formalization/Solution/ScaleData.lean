module

public import Solution.UnitScale

/-! # Simultaneous compactness of the rescaled factors, polynomial part and scalar -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

open CriticalFeedback.Dilation (coeffNorm_scale)

@[expose] def Chart.ratio (v : Chart) (a : ℕ) (e : Grades) (t : ℝ) :=
  v.normN a e (-1) / (t^e.g * v.core.T e a (-1) t)

structure ScaleData (a : ℕ) (e : Grades) (ρ : ℕ → ℝ) (v : ℕ → Chart)
    (c D p : RPoly) (b u : ℝ) : Prop where
  normC : coeffNorm c = 1
  normD : coeffNorm D = 1
  cLimit : PolyLimit e.g (fun i => unitScale (ρ i) ((v i).core.barC e)) c
  dLimit : PolyLimit (e.M a) (fun i => unitScale (ρ i) ((v i).core.barD e a (-1))) D
  pos : 0 < u
  ratio : Tendsto (fun i => (v i).ratio a e (ρ i)) atTop (𝓝 u)
  pLimit : PolyLimit e.s₀ (fun i => (normalize a e (-1) (v i)).π₀) p
  bLimit : Tendsto (fun i => (normalize a e (-1) (v i)).β) atTop (𝓝 b)

variable {c D p : RPoly} {b u : ℝ}

theorem ScaleData.hLimit (h : ScaleData a e ρ v c D p b u) :
    PolyLimit (e.g+2*e.M a)
      (fun i => C ((v i).core.T e a (-1) (ρ i))⁻¹ * dilate (ρ i) ((v i).core.H e a (-1)))
      (Hsharp c D) := unit_product_limit h.cLimit h.dLimit

theorem recovered.ratio_pos (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hu : Tendsto (fun i => (v i).ratio a e (ρ i)) atTop (𝓝 u)) : 0 < u := by
  obtain ⟨B,hB,hb⟩ := h.2.2.2.1.exists_pos
  refine (inv_pos.mpr hB).trans_le (ge_of_tendsto hu ?_)
  filter_upwards [h.2.1,hb.bound] with i hi ht
  have hs := mul_pos (pow_pos hi.1 e.g) (hi.2.1.1.T_pos ha hg hi.1)
  rw [Real.norm_of_nonneg hs.le,Real.norm_of_nonneg hi.2.2.le] at ht
  rw [Chart.ratio,le_div_iff₀ hs,inv_mul_le_iff₀ hB]
  exact ht

theorem recovered.compact_scalar (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hm : Positive a M) (hr : Rule a M y χ) :
    ∃ (φ : ℕ → ℕ) (p : RPoly) (b u : ℝ), StrictMono φ ∧
      PolyLimit e.s₀ (fun i => (normalize a e (-1) (v (φ i))).π₀) p ∧
      Tendsto (fun i => (normalize a e (-1) (v (φ i))).β) atTop (𝓝 b) ∧
      Tendsto (fun i => (v (φ i)).ratio a e (ρ (φ i))) atTop (𝓝 u) := by
  obtain ⟨δ,B,hδ,_,hB,hb⟩ := bounds a e M y χ ha hg hm hr
  obtain ⟨R,hR,hR'⟩ := h.2.2.1.exists_pos
  let w (i : ℕ) := {normalize a e (-1) (v i) with inv := (v i).ratio a e (ρ i)}
  have hs : ∀ᶠ i in atTop, (w i).bounded a e B R := by
    filter_upwards [h.2.1,hR'.bound,(tendsto_nhds_of_tendsto_nhdsWithin h.1).eventually
      (eventually_lt_nhds hδ)] with i hi ht hρ
    obtain ⟨hp,hv,hn⟩ := hi
    have hβ := (hb (ρ i) (-1) hp hρ (by simpa using hδ) (v i) hv).2.2.2.2
    refine ⟨hv.1,normalize_degree hv,normalize_unit hn,(natDegree_C_mul_le _ _).trans hv.2.1,?_,?_,?_⟩
    · change coeffNorm (C ((v i).normN a e (-1))⁻¹*(v i).π₀) ≤ _
      rw [coeffNorm_scale,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn,mul_comm]
      exact hβ.1
    · change |(v i).β / (v i).normN a e (-1)^2| ≤ _
      rw [abs_div,abs_of_pos (pow_pos hn _),div_le_iff₀ (pow_pos hn _)]
      exact hβ.2
    have hpos := mul_pos (pow_pos hp e.g) (hv.1.T_pos ha hg hp)
    change |(v i).ratio a e (ρ i)| ≤ R
    rw [Chart.ratio,abs_div,abs_of_pos hn,abs_of_pos hpos,div_le_iff₀ hpos]
    rwa [Real.norm_of_nonneg hn.le,Real.norm_of_nonneg hpos.le] at ht
  obtain ⟨φ,z,hφ,_,_,hz,hz',ht⟩ := compact_scaled_tail hB hs
  exact ⟨φ,z.π₀,z.β,z.inv,hφ,hz,hz',ht⟩

theorem recovered.extract (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hm : Positive a M) (hr : Rule a M y χ) :
    ∃ (φ : ℕ → ℕ) (c D p : RPoly) (b u : ℝ), StrictMono φ ∧
      ScaleData a e (ρ ∘ φ) (v ∘ φ) c D p b u := by
  obtain ⟨φ,c,D,hφ,hn,hn',hc,hd⟩ := h.compact_both ha hg
  obtain ⟨ψ,p,b,u,hψ,hp,hb,ht⟩ :=
    (h.along hφ.tendsto_atTop).compact_scalar ha hg hm hr
  exact ⟨_,c,D,p,b,u,hφ.comp hψ,hn,hn',hc.along hψ.tendsto_atTop,hd.along hψ.tendsto_atTop,
    (h.along (hφ.comp hψ).tendsto_atTop).ratio_pos ha hg ht,ht,hp,hb⟩

end CriticalFeedback.Reflection
