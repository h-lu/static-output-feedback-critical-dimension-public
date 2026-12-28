module

public import Solution.NormLower
public import Solution.ClosedDivisibility

/-! # The finite divisibility for the normalized polynomial -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a n : ℕ} {e : Grades} {v : Chart} {lam : ℝ} {y χ : Weights a} {ρ : ℝ}

@[expose] def factorβ (a : ℕ) (e : Grades) (lam : ℝ) := lam*(lam^(e.M a))^2

@[expose] def scaledDiv (a : ℕ) (e : Grades) (x : Core) (lam : ℝ) (u : RPoly) (β : ℝ) : Prop :=
  x.D a lam ∣ u*dilate lam u*x.w - C (factorβ a e lam * β)*x.Y a lam

theorem normalize_unit (h : 0 < v.normN a e lam) : coeffNorm (normalize a e lam v).u = 1 := by
  rw [normalize,coeffNorm_scale,abs_of_pos (inv_pos.mpr h)]
  exact inv_mul_cancel₀ h.ne'

theorem normalize_degree (h : v.ok a e y χ ρ lam) :
    (normalize a e lam v).u.natDegree ≤ e.s₀+K₀ a :=
  (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans h.2.2.2.2.2.1)

theorem normalize_div (h : v.ok a e y χ ρ lam) (hl : lam ≠ 0) :
    scaledDiv a e v.core lam (normalize a e lam v).u (normalize a e lam v).β := by
  let b := (v.normN a e lam)⁻¹
  let L := lam^(e.M a)
  have hβ : (normalize a e lam v).β = v.β*b^2 := by
    change v.β/_ = _
    rw [div_eq_mul_inv,← inv_pow]
  obtain ⟨q,hq⟩ := h.2.2.1
  refine ⟨C (factorβ a e lam*b^2)*q,?_⟩
  rw [hβ]
  change C b*(C L*v.u)*dilate lam (C b*(C L*v.u))*v.core.w -
    C (lam*L^2*(v.β*b^2))*_ = _ * (C (lam*L^2*b^2)*q)
  rw [dilate_scale,dilate_scale]
  have he : C lam * C lam⁻¹ = (1 : RPoly) := by rw [← map_mul,mul_inv_cancel₀ hl,map_one]
  simp only [map_mul,map_pow]
  linear_combination C lam*(C L)^2*(C b)^2 * hq -
    (C L)^2*(C b)^2*v.u*dilate lam v.u*v.core.w*he

theorem scaled_limit {x : ℕ → Core} {z : Core} {l b : ℕ → ℝ} {β : ℝ}
    {u : ℕ → RPoly} {U : RPoly} (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0)
    (ht : Tendsto l atTop (𝓝 lam)) (hx : ∀ᶠ i in atTop, (x i).ok e) (hz : coreLimit e x z)
    (hu : PolyLimit n u U) (hb : Tendsto b atTop (𝓝 β))
    (hd : ∀ᶠ i in atTop, scaledDiv a e (x i) (l i) (u i) (b i)) :
    scaledDiv a e z lam U β := by
  have h := (hu.prod (dilated_limit hu ht)).prod hz.2.2.2
  have hβ := (ht.mul ((ht.pow (e.M a)).pow 2)).mul hb
  exact dvd_limit (hz.D ha hx ht).coeffs (h.sub ((hz.Y ha hx ht).scaled hβ))
    ((hz.closed hx).DY_ne ha hg hl).1 hd

theorem factorβ_neg (a : ℕ) (e : Grades) : factorβ a e (-1) = -1 := by
  rw [factorβ,← pow_mul,mul_comm (e.M a) 2,pow_mul,neg_sq,one_pow,one_pow,mul_one]

end CriticalFeedback.Reflection
