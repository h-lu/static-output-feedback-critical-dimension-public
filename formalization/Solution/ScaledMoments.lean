module

public import Solution.ErrorBounds
public import Solution.MomentSeparation
public import Solution.NormalizeCore

/-! # Normalization at the scale of the moving nodes -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {x : Core} {ρ lam : ℝ}

theorem norm_factor {p : RPoly} (h : 0 < coeffNorm p) :
    ∃ f : RPoly, f.natDegree ≤ p.natDegree ∧ coeffNorm f = 1 ∧ p = C (coeffNorm p) * f := by
  refine ⟨C (coeffNorm p)⁻¹*p,natDegree_C_mul_le _ _,?_,?_⟩
  · rw [coeffNorm_scale,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ h.ne',map_one,one_mul]

theorem scaled_H (x : Core) (a : ℕ) (e : Grades) (ρ lam : ℝ) :
    let f := dilate ρ (x.barC e)
    let g := dilate ρ (x.barD e a lam)
    dilate ρ (x.H e a lam) = f * g * dilate lam g := by
  change dilHom ρ (_ * _ * dilHom lam _) =
    dilHom ρ _ * dilHom ρ _ * dilHom lam (dilHom ρ _)
  rw [map_mul,map_mul,dilHom_mul,dilHom_mul,mul_comm ρ]

theorem scaled_unit (ha : 1 ≤ a) (hx : x.ok e) (ht : 0 < x.T e a lam ρ) :
    ∃ f g : RPoly, f.natDegree ≤ e.g ∧ g.natDegree ≤ e.M a ∧
      coeffNorm f = 1 ∧ coeffNorm g = 1 ∧
      dilate ρ (x.H e a lam) = C (x.T e a lam ρ)*(f*g*dilate lam g) := by
  let F := dilate ρ (x.barC e)
  let G := dilate ρ (x.barD e a lam)
  have hp : 0 < coeffNorm F := lt_of_le_of_ne (coeffNorm_nonneg _) (by
    intro h
    change 0 < coeffNorm F * coeffNorm G^2 at ht
    rw [← h,zero_mul] at ht
    exact ht.false)
  have hq : 0 < coeffNorm G := lt_of_le_of_ne (coeffNorm_nonneg _) (by
    intro h
    change 0 < coeffNorm F * coeffNorm G^2 at ht
    rw [← h,zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
    exact ht.false)
  obtain ⟨f,hf,hn,hF⟩ := norm_factor hp
  obtain ⟨g,hg,hn',hG⟩ := norm_factor hq
  refine ⟨f,g,hf.trans ((dil_degree _ _).trans
    (natDegree_reflect_le.trans (max_le le_rfl hx.c_bound))),
    hg.trans ((dil_degree _ _).trans (natDegree_reflect_le.trans
      (max_le le_rfl (hx.D_bound ha _)))),hn,hn',?_⟩
  rw [scaled_H]
  change F * G * dilate lam G = C (coeffNorm F * coeffNorm G^2)*(f*g*dilate lam g)
  conv_lhs => rw [hF,hG,dilate_scale]
  rw [map_mul,map_pow]
  ring

theorem separated_moment (ha : 1 ≤ a) (hm : Positive a M) (hg : e.ok a) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ρ lam : ℝ, 0 < ρ → ρ ≤ 1 → |lam+1| < δ →
      ∀ x : Core, x.ok e → 0 < x.T e a lam ρ →
        ∃ i ≤ e.g, c*(ρ^e.g * x.T e a lam ρ) ≤
          |ρ^i * applyMom a M (X^i * dilate ρ (x.H e a lam))| := by
  obtain ⟨c,δ,hc,hδ,h⟩ := momentSeparation a M e ha hm hg
  refine ⟨c,δ,hc,hδ,fun ρ lam hp hu hl x hx ht => ?_⟩
  obtain ⟨f,g,hf,hd,hn,hn',he⟩ := scaled_unit ha hx ht
  obtain ⟨i,hi,hh⟩ := h lam hl f g hf hd hn hn'
  refine ⟨i,hi,?_⟩
  rw [he,mul_left_comm (X^i),mom_scale,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (pow_pos hp _),
    ← mul_assoc (ρ^i),mul_comm c]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hu hi) ht.le) hh
    hc.le (by positivity)

end CriticalFeedback.Reflection
