module

public import Solution.InfinityChart

/-! # Independent normalizations of the common factor, residual determinant and pair -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (coeffNorm_pos coeffNorm_scale coeffNorm_zero dilHom dilHom_C)
variable {a : ℕ} {l : Leading} {e : Grades} {c W₀ : RPoly} {U : Row} {lam : ℝ}

@[expose] def normalizedCore (l : Leading) (c W₀ : RPoly) (b t r : ℝ) : Core :=
  ⟨C r*l.h,C r*l.k,C b*c,C t*W₀⟩

theorem unit_scale {p : RPoly} (hp : p ≠ 0) : ∃ b : ℝ, b ≠ 0 ∧ coeffNorm (C b*p) = 1 := by
  have h := coeffNorm_pos hp
  exact ⟨_,(inv_pos.mpr h).ne',by
    rw [coeffNorm_scale,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']⟩

theorem pair_scale {p q : RPoly} (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ coeffNorm (C r*p)^2 + coeffNorm (C r*q)^2 = 1 := by
  have hp : 0 < coeffNorm p ^ 2 + coeffNorm q ^ 2 := by
    rcases h with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (coeffNorm_pos h)) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (coeffNorm_pos h))
  have hr := Real.sqrt_pos.mpr hp
  refine ⟨_,(inv_pos.mpr hr).ne',?_⟩
  rw [coeffNorm_scale,coeffNorm_scale,mul_pow,mul_pow,← mul_add,sq_abs,inv_pow,
    Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem core_normalize (hl : l.ok a) (he : e.ℓ = l.ℓ) (hc : common lam l.P e c U W₀) :
    ∃ b t r, b ≠ 0 ∧ t ≠ 0 ∧ r ≠ 0 ∧ (normalizedCore l c W₀ b t r).ok e := by
  obtain ⟨_,_,_,_,_,_,hh,hk,hn⟩ := hl
  obtain ⟨hne,hd,_,_,_,_,_,hw,hw'⟩ := hc
  obtain ⟨b,hb,hb'⟩ := unit_scale hne
  obtain ⟨t,ht,ht'⟩ := unit_scale hw
  obtain ⟨r,hr,hr'⟩ := pair_scale hn
  exact ⟨b,t,r,hb,ht,hr,⟨(natDegree_C_mul_le _ _).trans (hh.trans he.ge),
    (natDegree_C_mul_le _ _).trans (hk.trans he.ge),hr',(natDegree_C_mul_le _ _).trans hd,
    hb',(natDegree_C_mul_le _ _).trans hw',ht'⟩⟩

theorem dilate_scale (lam b : ℝ) (q : RPoly) : dilate lam (C b*q) = C b*dilate lam q := by
  change dilHom lam (C b*q) = _
  rw [map_mul,dilHom_C];rfl

theorem normalized_D (l : Leading) (c W₀ : RPoly) (b t r lam : ℝ) (a : ℕ) :
    (normalizedCore l c W₀ b t r).D a lam = C r * Dpoly a lam l.h l.k := by
  simp only [Core.D,Dpoly,normalizedCore,dilate_scale];ring

theorem normalized_Y (l : Leading) (c W₀ : RPoly) (b t r lam : ℝ) (a : ℕ) :
    (normalizedCore l c W₀ b t r).Y a lam = C r * Ypoly a lam l.h l.k := by
  simp only [Core.Y,Ypoly,normalizedCore,dilate_scale];ring

theorem normalized_P (l : Leading) (c W₀ : RPoly) (b t r lam : ℝ) (a : ℕ) :
    let p := Dpoly a lam l.h l.k
    (normalizedCore l c W₀ b t r).P a lam = C (b*r^2) * (c*p*dilate lam⁻¹ p) := by
  dsimp only
  rw [Core.P,normalized_D,dilate_scale,map_mul,map_pow]
  change C b*c * _ * _ = _
  ring

theorem normalized_finite {β : ℝ} {D Y u : RPoly} (h : finiteDiv lam β D Y W₀ u) (b t r : ℝ) :
    finiteDiv lam (b^2*t*r^3*β) (C r*D) (C r*Y) (C t*W₀) (C (b*r^2)*u) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨C (b^2*t*r^3)*q,?_⟩
  rw [dilate_scale]
  simp only [map_mul,map_pow]
  linear_combination (C b)^2*C t*(C r)^4 * hq

end CriticalFeedback.Reflection
