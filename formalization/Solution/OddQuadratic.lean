module

public import Solution.OddDeterminant

/-! # The last quadratic multiplier, including a potentially zero constant term -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

@[expose] def quad (B D : ℝ) : RPoly := X^2 + C B*X + C D

theorem quadratic_form {p : RPoly} (hp : p.natDegree = 2) :
    ∃ B D : ℝ, p = C p.leadingCoeff * quad B D := by
  have hn := leadingCoeff_ne_zero.mpr (show p ≠ 0 by
    intro h;rw [h,natDegree_zero] at hp;omega)
  refine ⟨p.coeff 1/p.leadingCoeff,p.coeff 0/p.leadingCoeff,?_⟩
  have h := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 3 by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,
    show p.coeff 2 = p.leadingCoeff by rw [← hp,coeff_natDegree]] at h
  rw [quad,mul_add,mul_add,← mul_assoc _ _ X,← map_mul,← map_mul,mul_div_cancel₀ _ hn,
    mul_div_cancel₀ _ hn]
  linear_combination h

theorem odd_det_scale (m F Z b c : ℝ) (h : RPoly) :
    oddDet m F Z (c*b) (C c*h) = C c*C c * oddDet m F Z b h := by
  simp only [oddDet,reflectionDet,negArg_add,negArg_mul,negArg_C,map_mul]
  ring

set_option maxHeartbeats 1200000 in
theorem odd_quad_formula {m F Z : ℝ} (hf : F = m^2*Z*(Z-1)) (b B D : ℝ) :
    oddDet m F Z b (quad B D) =
      C (-2*m*(oddK F Z+Z*b))*X^5 +
      C (-2*m*((2*D-B^2)*oddK F Z + Z*b*(D+3-m*B)))*X^3 +
      C (-2*(D^2*m*oddK F Z+3*D*Z*b*m-Z*b^2*m-B*b*(F^2+3*F+1)))*X := by
  rw [hf]
  simp only [oddDet,quad,oddA,oddP,oddQ,oddF,oddK,reflectionDet,negArg_add,negArg_mul,negArg_C,
    negArg_X,negArg_pow,negArg_sub,negArg_neg,negArg_one,negArg_three,
    map_neg,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat]
  ring

theorem odd_quad_forced {m F Z b B D : ℝ} (hm : 3 ≤ m) (hz : 5/2 < Z)
    (hf : F = m^2*Z*(Z-1)) (hd : oddDet m F Z b (quad B D) = 0) :
    b = -oddK F Z/Z ∧ D = B^2-m*B+3 := by
  rw [odd_quad_formula hf] at hd
  have h5 := congrArg (fun p : RPoly => p.coeff 5) hd
  have h3 := congrArg (fun p : RPoly => p.coeff 3) hd
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_zero] at h5 h3
  norm_num only [show (5 : ℕ) ≠ 3 by decide,show (3 : ℕ) ≠ 5 by decide,
    show (5 : ℕ) ≠ 1 by decide,show (3 : ℕ) ≠ 1 by decide,ite_true,ite_false,
    mul_zero,zero_add,add_zero,mul_one] at h5 h3
  have hu : -2*m ≠ 0 := by linarith
  have h₅ := (mul_eq_zero.mp h5).resolve_left hu
  have h₃ := (mul_eq_zero.mp h3).resolve_left hu
  refine ⟨(eq_div_iff (by linarith : Z ≠ 0)).mpr (by linarith),?_⟩
  rw [show Z*b = -oddK F Z by linarith] at h₃
  apply mul_left_cancel₀ (oddK_pos hm hz hf).ne'
  linear_combination h₃

theorem odd_small {m F Z b : ℝ} {p : RPoly} (hm : 3 ≤ m) (hz : 5/2 < Z)
    (hf : F = m^2*Z*(Z-1)) (hn : p ≠ 0) (hp : p.natDegree = 2)
    (hd : oddDet m F Z b p = 0) :
    ∃ b₁ B D : ℝ, b₁ = b / p.leadingCoeff ∧ p = C p.leadingCoeff * quad B D ∧
      b₁ = -oddK F Z/Z ∧ D = B^2-m*B+3 := by
  obtain ⟨B,D,he⟩ := quadratic_form hp
  have hu := leadingCoeff_ne_zero.mpr hn
  refine ⟨b/p.leadingCoeff,B,D,rfl,he,odd_quad_forced hm hz hf ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hu) (C_ne_zero.mpr hu))
  rw [mul_zero,← odd_det_scale,mul_div_cancel₀ _ hu,← he,hd]

end CriticalFeedback.Reflection
