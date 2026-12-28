module

public import Solution.OuterRemainder

/-! # Exclusion of reciprocal zeros beyond every multiple of the node scale -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {z : ℕ → ℂ} {c D p : RPoly} {b u : ℝ}

theorem Chart.expanded_product {V : Chart} {x : ℂ} {t : ℝ}
    (hv : V.ok a e y χ t (-1)) (hz : atC (V.core.barD e a (-1)) x = 0) :
    (phase a e : ℂ) * V.expanded a e y χ t x * V.expanded a e y χ t (-x) *
      atC (V.core.barW e) x =
    x^(e.g+1) * (-x)^(e.g+1) * (normalize a e (-1) V).β * atC (V.core.barY e a (-1)) x := by
  have he := Chart.at_infinity hv hz
  dsimp only at he
  simp only [expanded,normalize,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_mul_inv,← inv_pow]
  linear_combination x^(e.g+1) * (-x)^(e.g+1) * ((V.normN a e (-1):ℂ)⁻¹)^2 * he

theorem ScaleData.no_outer (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ)
    (hl : l.ok a e) (hrig : l.rigid a e)
    (hx : ∀ᶠ i in atTop, z i ≠ 0 ∧ atC ((v i).core.barD e a (-1)) (z i) = 0)
    (hf : Tendsto (fun i => (ρ i:ℂ)/z i) atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0)) :
    False := by
  have hw := s.outer_limit h ha hg hr
    (hx.mono fun i hi => ⟨hi.1,((v i).core.at_pair hi.2).1⟩) hf hz
  have hz' : Tendsto (fun i => -z i) atTop (𝓝 0) := by simpa using hz.neg
  have hf' : Tendsto (fun i => (ρ i:ℂ)/(-z i)) atTop (𝓝 0) := by simpa [div_neg] using hf.neg
  have hw' := s.outer_limit h ha hg hr
    (hx.mono fun i hi => ⟨neg_ne_zero.mpr hi.1,((v i).core.at_pair hi.2).2⟩) hf' hz'
  have lhs := ((hw.const_mul (phase a e:ℂ)).mul hw').mul (atC_limit h.barW hz)
  have rhs := (((hz.pow (e.g+1)).mul (hz'.pow (e.g+1))).mul s.bLimit.ofReal).mul
    (atC_limit (h.barY ha) hz)
  have he := tendsto_nhds_unique_of_eventuallyEq lhs rhs
    ((h.2.1.and hx).mono fun _ hi => Chart.expanded_product hi.1.2.1 hi.2.2)
  rw [atC_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,zero_mul,zero_mul] at he
  have hn := Complex.ofReal_ne_zero.mpr h.2.2.2.2.2.2.2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (phase_ne a e)) hn) hn)
    (Complex.ofReal_ne_zero.mpr (hl.W_coeff hrig)) he

theorem recovered.no_outer (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hm : Positive a M) (hr : Rule a M y χ) (hl : l.ok a e) (hrig : l.rigid a e)
    (hx : ∀ᶠ i in atTop, z i ≠ 0 ∧ atC ((v i).core.barD e a (-1)) (z i) = 0)
    (hf : Tendsto (fun i => (ρ i:ℂ)/z i) atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0)) :
    False := by
  obtain ⟨φ,c,D,p,b,u,hφ,hs⟩ := h.extract ha hg hm hr
  have ht := hφ.tendsto_atTop
  exact hs.no_outer (z := z ∘ φ) (h.along ht) ha hg hr hl hrig (ht.eventually hx)
    (hf.comp ht) (hz.comp ht)

end CriticalFeedback.Reflection
