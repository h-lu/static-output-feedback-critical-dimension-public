module

public import Solution.CofactorGrades

/-! # Common scaling of the pivot and the response -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {l : Block} {n m s k : ℕ} {q c : ℝ} {G : Graph}

theorem graphData.scale (h : graphData d l q c G) {a : ℝ} (ha : a ≠ 0) :
    graphData d l q c (scaleGraph a G) := by
  obtain ⟨hl,hw,hb,hm,hξ⟩ := h
  refine ⟨hl,mul_ne_zero (C_ne_zero.mpr ha) hw,hb,?_,?_⟩
  · intro j I J hi hj
    obtain ⟨f,hf,he⟩ := hm j I J hi hj
    exact ⟨_,hf.scale a,by simp only [scaleGraph,map_mul,he,mul_assoc]⟩
  change pullHom (C a * G.w) * liftedDet (bigH l.r q c G) =
    algebraMap ℝ RF (a*G.ξ) * t ^ exponentN d l
  rw [map_mul,pullHom_C,mul_assoc,show pullHom G.w * _ = _ from hξ,map_mul,mul_assoc]

theorem scaled_unit {w : Blade n m} (hd : ∀ r, (w r).natDegree ≤ k) (h : mass w ≠ 0) :
    mass (scaledBlade w) = 1 := by
  have he := mass_sq (w := scaledBlade w) (d := k)
    (fun r => (natDegree_C_mul_le _ _).trans (hd _))
  rw [scaled_mass hd h] at he
  nlinarith [show 0 ≤ mass (scaledBlade w) from Real.sqrt_nonneg _]

theorem omegaRep.scale {w : Blade (s+s) s} (h : omegaRep s q c G w) :
    omegaRep s q c (scaleGraph (mass w)⁻¹ G) (scaledBlade w) := by
  intro I
  rw [scaledBlade,map_mul,h I,← mul_assoc,← map_mul]
  rfl

theorem bladeLim.mass_one {w : ℕ → Blade n m} {z : Blade n m}
    (h : bladeLim k w z) (hw : ∀ i, mass (w i) = 1) : mass z = 1 := by
  have he : (∑ r, coeffDot k (z r) (z r)) = 1 := by
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun r _ =>
      (h r).coeffs.dot (h r).coeffs k))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr (fun r => (h r).2.1)] with i hi
    rw [← mass_sq (w := w i) hi,hw,one_pow]
  rw [← mass_sq (fun r => (h r).1)] at he
  nlinarith [show 0 ≤ mass z from Real.sqrt_nonneg _]

theorem approach.comp {q c : ℕ → ℝ} (h : approach q c) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    approach (q ∘ ψ) (c ∘ ψ) :=
  ⟨fun _ => h.1 _,h.2.1.comp hψ.tendsto_atTop,h.2.2.comp hψ.tendsto_atTop⟩

theorem normalizeCofactor : NormalizeCofactor := by
  intro d l s hd hl hs q c G h hg
  choose Ω hΩ hpos hdeg using fun i =>
    (cofactorGrades d l s hd hl hs (q i) (c i) (G i) (h.1 i) (hg i)).1
  obtain ⟨ψ,Z,hψ,hz,_⟩ := blade_compact Ω hdeg (fun i => (hpos i).ne')
  exact ⟨ψ,fun i => (mass (Ω (ψ i)))⁻¹,fun i => scaledBlade (Ω (ψ i)),Z,hψ,
    fun _ => inv_pos.mpr (hpos _),h.comp hψ,
    fun i => ⟨(hg _).scale (inv_ne_zero (hpos _).ne'),(hΩ _).scale,
      scaled_unit (hdeg _) (hpos _).ne'⟩,hz⟩

end CriticalFeedback.Dilation
