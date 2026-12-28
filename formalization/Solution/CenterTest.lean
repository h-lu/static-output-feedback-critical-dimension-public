module

public import Solution.CenterAverage

/-! # The paired line factor and the tested first variation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {q a : ℕ → ℝ} {U G : ℕ → Vec (layout d).n}
  {Z Y : Vec (layout d).n} {π j : ℕ} {w : Fin (ell d) → ℝ}

theorem inv_tendsto (ht : Tendsto q atTop (𝓝 (-1))) :
    Tendsto (fun i => (q i)⁻¹) atTop (𝓝 (-1)) := by
  simpa using ht.inv₀ (by norm_num : (-1:ℝ) ≠ 0)

theorem factor_limit (hd : d.valid) (hc : d.centered) (ht : Tendsto q atTop (𝓝 (-1)))
    (h : ∀ i, validQ (q i) ∧ First d (q i) (U i) (G i) (a i))
    (ha : Tendsto a atTop (𝓝 0))
    (hu : vlim (layout d).h (fun i => reflect (layout d).h ∘ U i) Z)
    (hg : vlim (layout d).dG (fun i => reflect (layout d).dG ∘ G i) Y) :
    (X^2-C (X^2) : Polynomial RPoly)^(((layout d).g-1)/2+1) ∣ phi2 Z Y := by
  have he := corrected_limit (s := layout d) (inv_tendsto ht) (ha.mul (reverseFactor_limit ht _))
    hu hg (fun i => (h i).2.grades.2.1.reflect) (CoeffTendsto.const _ (X^d.e*sqSub (E₀ d)))
    (fun i => (h i).2.corrected hd hc (h i).1)
  obtain ⟨r,hr⟩ := odd_g hd hc
  have hk : (layout d).g+1 = 2*(((layout d).g-1)/2+1) := by omega
  rw [hk,pairs_at_reflection] at he
  simpa only [corrected,zero_mul,map_zero,mul_zero,sub_zero] using he

theorem mean_limit (hd : d.valid) (hc : d.centered) (ht : Tendsto q atTop (𝓝 (-1)))
    (h : ∀ i, validQ (q i) ∧ First d (q i) (U i) (G i) (a i))
    (hu : vlim (layout d).h (fun i => reflect (layout d).h ∘ U i) Z)
    (hg : vlim (layout d).dG (fun i => reflect (layout d).dG ∘ G i) Y)
    (hπ : π ≤ 1) (hj : ((layout d).g-1)/2 ≤ j)
    (hw : Function.Injective w) (hz : ∀ i, (E₀ d).eval (w i) = 0) :
    let T := deriv (part π Y) j
    nodalMean (E₀ d) (V₀ d) w
      (test (variation (part 0 Z) (part 1 Z)) T (deriv T 1)) = 0 := by
  have hm := (wedgeVariation _ _ _ _ _ (fun i => (h i).1.inv) (inv_tendsto ht) hu).2
  have hT := (hg.part π).deriv j
  have he := nodalMean_limit (E₀ d) (V₀ d) w (hm.test hT (hT.deriv 1))
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [test_scaleM,nodalMean_scale,(h i).2.mean hd hc (h i).1 hπ hj hw hz,mul_zero]

theorem centerTest : CenterTest := by
  intro d hd hc
  dsimp only
  intro q a U G ht h ha
  obtain ⟨ψ,Z,Y,hψ,hu,hg⟩ := pair_compact (fun i => (h i).2.grades.1.reflect)
    (fun i => (h i).2.grades.2.1.reflect)
    (fun i => (h i).2.grades.2.2.1.reflect (h i).2.grades.1)
    (fun i => (reflect_normV (h i).2.grades.2.1).trans (h i).2.grades.2.2.2)
  have hq := ht.comp hψ.tendsto_atTop
  have hf := factor_limit hd hc hq (fun i => h (ψ i)) (ha.comp hψ.tendsto_atTop) hu hg
  refine ⟨ψ,Z,Y,hψ,hu,hg,hu.isometry (fun i =>
    (h _).2.grades.2.2.1.reflect (h _).2.grades.1),
    hg.unit (fun i => (reflect_normV (h _).2.grades.2.1).trans (h _).2.grades.2.2.2),
    hf,fun π hπ => ⟨line_kills (parity_dvd hπ hf),?_⟩⟩
  exact fun j hj w hw hz => mean_limit hd hc hq (fun i => h (ψ i)) hu hg hπ hj hw hz

end CriticalFeedback.Dilation.Centered
