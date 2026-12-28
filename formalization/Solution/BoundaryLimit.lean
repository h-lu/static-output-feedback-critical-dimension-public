module

public import Solution.BoundaryRate

/-! # The boundary coefficient on the same sequence of actual normalized frames -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {q : ℕ → ℝ} {x : ℕ → Sample (layout d)} {z : SecondData (layout d)}
  {s : Lists} {v : Values s} {a : ℕ → Values s}

theorem limits.projection (h : limits s a v) (ω : ℕ) :
    Tendsto (fun i => tailProjection s ω (a i)) atTop (𝓝 (tailProjection s ω v)) := by
  have hy : vlim s.dG (fun i => tailColumn s ω (a i)) (tailColumn s ω v) := by
    unfold tailColumn
    by_cases hp : matching s ω
    · simp only [ite_eq_left hp];exact h.2.1.2.2.1
    simp only [ite_eq_right hp];exact h.2.1.2.2.2
  exact tendsto_finsetSum univ fun i _ =>
    ((h.1 i).coeffs _).mul ((hy i).coeffs _)

theorem actual_boundary (hd : d.valid) (hm : d.moving) (q : ℝ) (x : Sample (layout d))
    (hq : validQ q) (hx : sampleAt (layout d) q x) (hu : prepared (layout d) q false x) :
    let s := layout d
    let v := valuesAt s q x
    (test (scaleM (C (δ q)⁻¹) (mpart (1-lam d) (MW s q x))) v.Cstar (deriv v.Cstar 1)).coeff
      (ell d-2) =
      tailRate s 0 q * tailProjection s 0 v + tailRate s 1 q * tailProjection s 1 v := by
  intro s v
  have he := ell_eq hd hm
  have ht := lam_eq hd hm
  have hl := ell_ge hd
  have hp := hd.2.2.1
  have hu' : x.α = 1 ∧ x.β = 1 := hu.2
  have h := (boundaryExpansion d hd hm q x hq hx hu'.1 hu'.2).2
  rw [test_scaleM,coeff_C_mul,← test_parity _ _ _ (show 1-lam d ≤ 1 by omega),
    coeff_parity (by omega),show 2*(ell d-2)+(1-lam d) = d.L-4 by omega,
    ← div_eq_inv_mul]
  unfold v
  rw [tailRate_eq s 0 hq,tailRate_eq s 1 hq,← mul_add]
  exact h

theorem ActualForms.boundary (h : ActualForms d false q x z) (hd : d.valid) (hm : d.moving)
    {c₀ c₁ : ℝ}
    (h₀ : Tendsto (tailRate (layout d) 0) (𝓝[≠] (-1)) (𝓝 c₀))
    (h₁ : Tendsto (tailRate (layout d) 1) (𝓝[≠] (-1)) (𝓝 c₁)) :
    (test z.W₁ z.v.Cstar (deriv z.v.Cstar 1)).coeff (ell d-2) =
      c₀*tailProjection (layout d) 0 z.v + c₁*tailProjection (layout d) 1 z.v := by
  have ht := limit_punctured h.tends h.valid
  have hy := h.values.2.1.2.2.1.deriv (nC (layout d))
  apply tendsto_nhds_unique ((h.smallW.test hy (hy.deriv 1)).coeffs (ell d-2))
  apply (((h₀.comp ht).mul (h.values.projection 0)).add
    ((h₁.comp ht).mul (h.values.projection 1))).congr'
  exact Eventually.of_forall fun i => (actual_boundary hd hm _ _
    (h.valid i) (h.sample i) (h.ready i)).symm

end CriticalFeedback.Dilation.Move

