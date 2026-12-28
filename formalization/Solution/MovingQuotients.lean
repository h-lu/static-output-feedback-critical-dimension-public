module

public import Solution.MovingNodes

/-! # Derivative quotients at the moving nodes -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {z : ℝ}

theorem direct_identity (hd : d.valid) (hm : d.moving) (ho : d.e = 1) :
    (X+C 4)*(2*derivative (E d)) = C (d.L:ℝ)*E d+C (2*((d.L:ℝ)+1))*Q d := by
  obtain ⟨he,hq⟩ := direct_polys hd hm ho
  have hn : 1 ≤ d.L := by have := hd.L_four;omega
  have ht := P_derivative (d.L-1)
  rw [Nat.sub_add_cancel hn,he,hq,derivative_sqSub,Nat.cast_sub hn,Nat.cast_one,
    sub_add_cancel,show (d.L:ℝ)-1+2=d.L+1 by ring] at ht
  apply sqSub_injective
  rw [sqSub_add,sqSub_mul,sqSub_add,sqSub_mul,sqSub_mul,sqSub_mul,sqSub_C,sqSub_C,
    sqSub_C,sqSub_X,sqSub_two,map_ofNat]
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  linear_combination ht

theorem direct_quotient (hd : d.valid) (hm : d.moving) (ho : d.e = 1)
    (he : (E d).eval z = 0) (hn : (derivative (E d)).eval z ≠ 0) :
    pVal d z = (z+4)/((d.L:ℝ)+1) := by
  have h := congrArg (Polynomial.eval z) (direct_identity hd hm ho)
  simp only [eval_mul,eval_add,eval_X,eval_C,eval_ofNat,he,mul_zero,zero_add] at h
  apply (div_eq_div_iff hn (by positivity : (d.L:ℝ)+1 ≠ 0)).mpr
  linarith

theorem mixed_quotient (hd : d.valid) (hm : d.moving) (ho : d.e ≠ 1)
    (he : (E d).eval z = 0) : pVal d z = z*(1+4*z)/d.L := by
  obtain ⟨_,_,hE,hQ⟩ := mixed_shape hd hm ho
  have hl := hd.L_four
  let n := d.L-2
  have hn : d.L-1 = n+1 := by unfold n;omega
  rw [hE,hn] at he
  have hr := (reverseP_at_root he).2
  rw [show (n:ℝ)+2=d.L by exact_mod_cast show n+2=d.L by unfold n;omega] at hr
  have hq : (Q d).eval z = -(z*(reverseP n).eval z) := by
    rw [hQ,show d.L = n+2 by omega,reverseP,eval_neg,eval_add,he,eval_mul,eval_X,zero_add]
  rw [pVal,hq,hE,hn,neg_div,mul_div_assoc,hr]
  ring

theorem κ_identity (hd : d.valid) (hm : d.moving)
    (he : (E d).eval z = 0) (hn : (derivative (E d)).eval z ≠ 0) :
    (weightP d).eval z * (K d).eval z = κ d * (Q d).eval z := by
  by_cases ho : d.e = 1
  · have h := (div_eq_div_iff hn (by positivity : (d.L:ℝ)+1 ≠ 0)).mp
      (direct_quotient hd hm ho he hn)
    simp only [weightP,K,κ,ho,ite_true,eval_add,eval_mul,eval_ofNat,eval_X]
    linear_combination -2*h
  have hl := hd.L_four
  have h := (div_eq_div_iff hn (by exact_mod_cast show d.L ≠ 0 by omega : (d.L:ℝ) ≠ 0)).mp
    (mixed_quotient hd hm ho he)
  simp only [weightP,K,κ,ite_eq_right ho,eval_sub,eval_mul,eval_neg,eval_one,eval_ofNat,
    eval_X,he,mul_zero]
  linear_combination -2*h

end CriticalFeedback.Dilation.Move
