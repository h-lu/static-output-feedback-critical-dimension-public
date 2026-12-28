module

public import Solution.SurvivingPrefixes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Positivity and linearity of the semicircle integral -/

public section
noncomputable section
open Polynomial Real MeasureTheory Filter Topology
namespace CriticalFeedback

theorem weight_continuous : Continuous weight := by unfold weight;fun_prop

theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := by unfold weight;positivity

theorem weight_pos {x : ℝ} (h : inside x) : 0 < weight x := by
  have h' : 0 < 4 - x^2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]
  exact div_pos (Real.sqrt_pos.mpr h') (by positivity)

theorem mean_interval (f : ℝ → ℝ) :
    mean f = ∫ x in (-2 : ℝ)..2, f x * weight x := by
  rw [mean,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]

theorem mean_strict {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, inside x → 0 ≤ f x) (hp : ∃ x, inside x ∧ 0 < f x) : 0 < mean f := by
  obtain ⟨x,hx,ht⟩ := hp
  rw [mean_interval]
  apply intervalIntegral.integral_pos (by norm_num) (hf.mul weight_continuous).continuousOn _
    ⟨x,⟨hx.1.le,hx.2.le⟩,mul_pos ht (weight_pos hx)⟩
  rintro y ⟨hy,hz⟩
  rcases hz.eq_or_lt with rfl|hz
  · norm_num [weight]
  exact mul_nonneg (h y ⟨hy,hz⟩) (weight_nonneg y)

theorem positive_near_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, 0 ≤ f x)
    (hp : ∀ᶠ x in 𝓝[≠] (0 : ℝ), f x ≠ 0) : 0 < mean f := by
  apply mean_strict hf (fun x _ => h x)
  have hu : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-2 : ℝ) 2 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  exact ((hu.and hp).mono fun x hx => And.intro hx.1 ((h x).lt_of_ne hx.2.symm)).exists

theorem mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean_interval,add_mul]
  exact intervalIntegral.integral_add ((hf.mul weight_continuous).intervalIntegrable _ _)
    ((hg.mul weight_continuous).intervalIntegrable _ _)

theorem mean_mul (a : ℝ) (f : ℝ → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  simp only [mean_interval,mul_assoc,intervalIntegral.integral_const_mul]

@[expose] def momentMap : RPoly →ₗ[ℝ] ℝ where
  toFun := moment
  map_add' p q := by simpa only [moment,eval_add] using mean_add p.continuous q.continuous
  map_smul' a p := by
    change mean (fun x => (a • p).eval x) = a * moment p
    simp only [smul_eq_C_mul,eval_mul,eval_C,mean_mul,moment]

theorem moment_square {f : RPoly} (h : f ≠ 0) : 0 < moment (f^2) := by
  apply positive_near_zero (f^2).continuous (fun x => by rw [eval_pow];exact sq_nonneg _)
  exact eventually_eval_ne (pow_ne_zero _ h) _

namespace Dilation

@[expose] def scMap : RPoly →ₗ[ℝ] ℝ where
  toFun := sc
  map_add' p q := by
    simp only [sc,axis,eval₂_add,Complex.add_re]
    exact mean_add (Complex.continuous_re.comp (axis_continuous p))
      (Complex.continuous_re.comp (axis_continuous q))
  map_smul' a p := by
    change sc (a • p) = a * sc p
    simp only [sc,smul_eq_C_mul,axis,eval₂_mul,eval₂_C,Complex.ofRealHom_eq_coe,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mean_mul]

theorem sc_positive {p : RPoly} (hp : p ≠ 0)
    (h : ∀ y, (axis p y).im = 0 ∧ 0 ≤ (axis p y).re) : 0 < sc p := by
  apply positive_near_zero (Complex.continuous_re.comp (axis_continuous p)) (fun y => (h y).2)
  filter_upwards [axis_eventually hp 0] with y hy
  exact fun he => hy (Complex.ext he (h y).1)

end Dilation
end CriticalFeedback
