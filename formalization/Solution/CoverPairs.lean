module

public import Solution.CoverSwap

/-! # Exact coordinates in the quadratic field -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

theorem pair_eval (a b : RF) : pairValue a b = coverHom a + t * coverHom b := by
  rw [pairValue,subst_cover]

theorem pair_swap (a b : RF) :
    swapHom (pairValue a b) = coverHom a + swapHom t * coverHom b := by
  rw [pair_eval,map_add,map_mul,swap_fixed,swap_fixed]

theorem pair_gap (a b : RF) :
    pairValue a b - swapHom (pairValue a b) = (t-swapHom t) * coverHom b := by
  rw [pair_swap,pair_eval]
  ring

theorem pair_unique {a b c d : RF} (h : pairValue a b = pairValue c d) :
    a = c ∧ b = d := by
  have hb : b = d := coverHom.injective (mul_left_cancel₀ diff_ne (by
    rw [← pair_gap,← pair_gap,h]))
  rw [pair_eval,pair_eval,hb] at h
  exact ⟨coverHom.injective (add_right_cancel h),hb⟩

theorem pair_cross (a b c d : RF) :
    pairValue a b * swapHom (pairValue c d) - swapHom (pairValue a b) * pairValue c d =
      (swapHom t - t) * coverHom (a*d-b*c) := by
  rw [pair_swap,pair_swap,pair_eval,pair_eval,map_sub,map_mul,map_mul]
  ring

theorem pair_product (a b c d : RF) :
    pairValue a b * pairValue c d = pairValue (a*c+b*d) (a*d+b*c+t*b*d) := by
  simp only [pair_eval,map_add,map_mul,cover_t]
  linear_combination coverHom b * coverHom d * quadratic_t

theorem pair_times_t (a b : RF) : t * pairValue a b = pairValue b (a+t*b) := by
  simp only [pair_eval,map_add,map_mul,cover_t]
  linear_combination coverHom b * quadratic_t

theorem pair_adjoint (a b : RF) :
    swapHom (pairValue a b) = pairValue (a+t*b) (-b) := by
  rw [pair_swap,pair_eval,map_add,map_mul,cover_t,map_neg,← trace_t]
  ring

theorem pair_norm (a b : RF) :
    pairValue a b * swapHom (pairValue a b) = coverHom (a^2 + t*a*b - b^2) := by
  rw [pair_swap,pair_eval,map_sub,map_add,map_pow,map_pow,map_mul,map_mul,cover_t,← trace_t]
  linear_combination coverHom b ^ 2 * norm_t

theorem pair_poly (f : RPoly) : ∃ a b, embed f = pairValue a b := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨algebraMap ℝ RF c,0,by rw [pair_eval,cover_real,embed_C,map_zero,mul_zero,add_zero]⟩
  | add p q hp hq =>
    obtain ⟨a,b,he⟩ := hp
    obtain ⟨x,y,hf⟩ := hq
    refine ⟨a+x,b+y,?_⟩
    rw [map_add,he,hf,pair_eval,pair_eval,pair_eval,map_add,map_add]
    ring
  | monomial k z h =>
    obtain ⟨a,b,ha⟩ := h
    exact ⟨b,a+t*b,by rw [pow_succ,← mul_assoc,map_mul,ha,mul_comm];exact pair_times_t a b⟩

theorem pair_exists (x : RF) : ∃ a b, x = pairValue a b := by
  induction x using RatFunc.induction_on with
  | f f g hg =>
    obtain ⟨a,b,hf⟩ := pair_poly f
    obtain ⟨c,d,hd⟩ := pair_poly g
    have hn : swapHom (pairValue c d) ≠ 0 := (map_ne_zero_iff _ swapHom.injective).mpr
      (hd.symm.trans_ne (embed_ne_zero.mpr hg))
    change ∃ a b, embed f / embed g = pairValue a b
    rw [hf,hd,← mul_div_mul_right _ _ hn,pair_norm,pair_adjoint,pair_product]
    let z := c^2+t*c*d-d^2
    refine ⟨(a*(c+t*d)+b*(-d))/z,(a*(-d)+b*(c+t*d)+t*b*(-d))/z,?_⟩
    rw [pair_eval,pair_eval,map_div₀,map_div₀,add_div,mul_div_assoc]

theorem pair_basis (x : RF) : ∃! z : RF × RF, x = pairValue z.1 z.2 := by
  obtain ⟨a,b,ha⟩ := pair_exists x
  refine ⟨(a,b),ha,fun y hy => ?_⟩
  obtain ⟨h,k⟩ := pair_unique (hy.symm.trans ha)
  exact Prod.ext h k

end CriticalFeedback.Dilation
