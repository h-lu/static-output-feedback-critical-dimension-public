module

public import Solution.CoreBounds

/-! # Reversed divisibility at all points of the projective line -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
variable {a : ℕ} {ρ lam β : ℝ} {e : Grades} {y χ : Weights a} {v : Chart} {f Z : RF}
  {x : Core} {u : RPoly}

theorem infinity_div (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0) (hx : ∀ i, ρ*y i ≠ 0)
    (hv : v.core.ok e) (hu : v.u.natDegree ≤ e.s₀+K₀ a)
    (h : v.reversal a e y χ ρ lam)
    (hd : finiteDiv lam v.β (v.core.D a lam) (v.core.Y a lam) v.core.w v.u)
    (hf : scalar (lam^(e.M a)) * reciprocal e.s₀ f =
      embed v.π₀ + partials (fun i => ρ*y i)
        (fun i => χ i * (v.core.H e a lam).eval (ρ*y i)))
    (hz : inverseVar Z / tRF ∈ atZero.ring)
    (hs : f * stretch lam f * embed v.core.w / scalar lam =
      scalar v.β * embed (v.core.Y a lam) - Z * embed (v.core.D a lam)) :
    v.infinityDiv a e y χ ρ lam := by
  obtain ⟨g,hm,hg'⟩ := big_atZero hx hf
  obtain ⟨r,hr,hr'⟩ := big_awayZero hu h
  obtain ⟨T,ht,he⟩ := finite_quotient hl hd
  have hh : v.core.H e a lam =
      v.core.barC e * v.core.barD e a lam * dilate lam (v.core.barD e a lam) := rfl
  have hp {f Z : RF} := reverse_scalar (f := f) (Z := Z) (β := v.β) hl (e.M_pos a) (hg.sj ha) hv.w_bound
    (hv.Y_bound ha lam) (hv.D_bound ha lam)
  exact both_charts_dvd
    (product_congruence hl hh hm hg' (atZero.ring.neg_mem hz) (hp hs))
    (product_congruence hl hh hr hr' (awayZero.ring.neg_mem ht) (hp he))

/-- Normalized data in the finite variable, before the choice of the polynomial at infinity. -/
@[expose] def ChartInput (a : ℕ) (e : Grades) (y χ : Weights a) (ρ lam : ℝ)
    (x : Core) (u : RPoly) (β : ℝ) (f Z : RF) : Prop :=
  let D := nodes a y χ ρ
  x.ok e ∧ finiteDiv lam β (x.D a lam) (x.Y a lam) x.w u ∧
  embed u = f - r₀ D * embed (x.P a lam) ∧
  f * stretch lam f * embed x.w / scalar lam =
    scalar β * embed (x.Y a lam) - Z * embed (x.D a lam) ∧
  (∃ r : RPoly, r.natDegree ≤ e.s₀ ∧ f = embed r +
    partials D.z (fun i => D.ξ i * D.z i * (x.P a lam).eval (D.z i))) ∧
  inverseVar Z / tRF ∈ atZero.ring

theorem ChartInput.finish (h : ChartInput a e y χ ρ lam x u β f Z)
    (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0) (hx : ∀ i, ρ*y i ≠ 0) :
    ∃ π₀, Chart.ok ⟨x,u,π₀,β⟩ a e y χ ρ lam ∧
      scalar (lam^(e.M a)) * reciprocal e.s₀ f =
        embed π₀ + partials (fun i => ρ*y i) (fun i => χ i * (x.H e a lam).eval (ρ*y i)) := by
  obtain ⟨hv,hd,hu,hs,hr,hz⟩ := h
  have hp := hv.P_bound ha hg lam
  have hh := hv.H_eq ha hg hl
  obtain ⟨π₀,hπ,hf⟩ := reciprocal_fraction hx hp hh hr
  let v : Chart := ⟨x,u,π₀,β⟩
  have hb : v.u.natDegree ≤ e.s₀+K₀ a := polynomial_bound
    (hp.trans (by omega : e.s₀+1+K₀ a ≤ e.s₀+K₀ a+1)) (by omega) hr hu
  have hrev : v.reversal a e y χ ρ lam := reciprocal_correction hx hp hh hu hf
  exact ⟨π₀,⟨hv,hπ,hd,infinity_div ha hg hl hx hv hb hrev hd hf hz hs,
    hrev,high_law hb hrev⟩,hf⟩

end CriticalFeedback.Reflection
