module

public import Solution.SemicircleMean

/-! # Semicircle orthonormality by the cosine substitution -/

public section
noncomputable section
open Polynomial Real MeasureTheory
namespace CriticalFeedback

theorem S_sine (n : ℕ) (x : ℝ) :
    (S n).eval (2*cos x) * sin x = sin (((n:ℝ)+1) * x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [S]
  | one =>
    rw [S,eval_X,Nat.cast_one,one_add_one_eq_two,sin_two_mul]
    ring
  | more n h g =>
    rw [S,eval_sub,eval_mul,eval_X,sub_mul,mul_assoc _ ((S _).eval _),g,h]
    push_cast
    rw [show ((n:ℝ)+2+1)*x = ((n:ℝ)+1+1)*x+x by ring,
      show ((n:ℝ)+1)*x = ((n:ℝ)+1+1)*x-x by ring,sin_add,sin_sub]
    ring

theorem weight_cos {x : ℝ} (hx : x ∈ Set.uIcc (0:ℝ) π) :
    weight (2 * cos x) = sin x / π := by
  rw [Set.uIcc_of_le Real.pi_pos.le] at hx
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  rw [weight,show 4 - (2 * cos x)^2 = (2*sin x)^2 by nlinarith [sin_sq_add_cos_sq x],
    Real.sqrt_sq (by positivity)]
  ring

theorem cosine_integral (k : ℤ) :
    (∫ x in (0:ℝ)..π, cos ((k:ℝ)*x)) = if k = 0 then π else 0 := by
  split_ifs with hk
  · subst k
    simp
  rw [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hk),
    integral_cos,Real.sin_int_mul_pi,mul_zero,Real.sin_zero,sub_zero,smul_zero]

theorem cosine_frequency (m n : ℕ) (x : ℝ) :
    cos (((m:ℤ)-n:ℤ) * (x:ℝ)) - cos (((m:ℤ)+n+2:ℤ) * (x:ℝ)) =
      2 * sin (((m:ℝ)+1)*x) * sin (((n:ℝ)+1)*x) := by
  push_cast
  rw [show ((m:ℝ)-n)*x = ((m:ℝ)+1)*x - ((n:ℝ)+1)*x by ring,
    show ((m:ℝ)+n+2)*x = ((m:ℝ)+1)*x + ((n:ℝ)+1)*x by ring,cos_sub,cos_add]
  ring

theorem mean_cos (f : ℝ → ℝ) (hf : Continuous f) :
    mean f = ∫ x in (0:ℝ)..π, f (2 * cos x) * weight (2 * cos x) * (2 * sin x) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := fun x => 2*cos x) (f' := fun x => 2 * -sin x) (g := fun x => f x * weight x)
    (fun x _ => (hasDerivAt_cos x).const_mul 2) (by fun_prop)
    (hf.mul weight_continuous)
  simp only [Function.comp_apply,cos_zero,cos_pi,mul_one,mul_neg,intervalIntegral.integral_neg] at h
  conv_rhs at h => rw [intervalIntegral.integral_symm]
  rw [mean_interval]
  exact (neg_injective h).symm

theorem moment_S_mul (m n : ℕ) : moment (S m * S n) = if m = n then 1 else 0 := by
  rw [moment,mean_cos _ (S m * S n).continuous]
  let a : ℤ := (m:ℤ)-n
  let b : ℤ := (m:ℤ)+n+2
  have he : (∫ x in (0:ℝ)..π, (S m * S n).eval (2*cos x) * weight (2*cos x) * (2*sin x)) =
      ∫ x in (0:ℝ)..π, (1 / π) * (cos ((a:ℝ)*x) - cos ((b:ℝ)*x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [a,b]
    rw [eval_mul,weight_cos hx,cosine_frequency,← S_sine,← S_sine]
    ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,cosine_integral,
    cosine_integral,ite_eq_right (show b ≠ 0 by unfold b;omega)]
  · by_cases h : m = n
    · rw [ite_eq_left (show a = 0 by unfold a;omega),sub_zero,one_div,inv_mul_cancel₀ pi_ne_zero,
        ite_eq_left h]
    rw [ite_eq_right (show a ≠ 0 by unfold a;omega),sub_zero,mul_zero,ite_eq_right h]
  all_goals apply Continuous.intervalIntegrable;fun_prop

end CriticalFeedback
