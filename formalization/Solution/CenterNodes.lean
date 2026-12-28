module

public import Solution.ReverseNodes

/-! # Reversed targets and the exact quotient at each real node -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Dilation.Centered
variable {d : Size}

theorem V₀_eq (d : Size) : V₀ d = reverseP (top d) := by rw [V₀,reflect_P,evenPart_sqSub]
theorem E₀_eq (d : Size) : E₀ d = reverseP (d.L-d.e) := by rw [E₀,reflect_P,evenPart_sqSub]

theorem reversed_coprime (hd : d.valid) :
    IsCoprime (sqSub (V₀ d)) (X^d.e*sqSub (E₀ d)) := by
  have := hd.2.2.1
  have := hd.L_four
  rw [V₀_eq,E₀_eq]
  apply (reverseP_sq_X _).pow_right.mul_right
  rcases show d.e = 0 ∨ d.e = 1 by omega with he|he
  · rw [top,he,Nat.sub_zero,Nat.add_zero]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d.L)] using reverseP_sq_coprime (d.L-1)
  rw [show top d = d.L-d.e+1 by unfold top;omega]
  exact (reverseP_sq_coprime _).symm

theorem center_ratio (hd : d.valid) {w : ℝ} (hz : (E₀ d).eval w = 0) :
    (derivative (E₀ d)).eval w ≠ 0 ∧
      (V₀ d).eval w/(derivative (E₀ d)).eval w =
        -(w^d.e*(1+4*w))/((d.L:ℝ)+1-d.e) := by
  have := hd.2.2.1
  have := hd.L_four
  let n := d.L-d.e-1
  have hn : d.L-d.e = n+1 := by unfold n;omega
  rw [E₀_eq,hn] at hz
  have hv : (V₀ d).eval w = w^d.e * (reverseP n).eval w := by
    rw [V₀_eq]
    rcases show d.e = 0 ∨ d.e = 1 by omega with he|he
    · rw [show top d = n by unfold top;omega,he,pow_zero,one_mul]
    rw [show top d = n+2 by unfold top;omega,reverseP,eval_add,eval_mul,eval_X,hz,
      zero_add,he,pow_one]
  have ht : (d.L:ℝ)+1-d.e = n+2 := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast show d.L+1 = n+2+d.e by omega
  rw [E₀_eq,hn,hv,ht,mul_div_assoc,(reverseP_at_root hz).2]
  exact ⟨(reverseP_at_root hz).1,by ring⟩

theorem centerNodes : CenterNodes := by
  intro d hd hc
  have := hd.2.2.1
  have := hd.L_four
  have he : E₀ d = reverseP (2*ell d) := by rw [E₀_eq,(parity_ell hd hc).2]
  refine ⟨by rw [V₀_eq,reflect_P],?_,reversed_coprime hd,he ▸ (reverseP_monic _).2,
    reverseNode,reverseNode_inj,?_⟩
  · have hw := reflect_extra (P_degree (d.L-d.e)).le d.e
    rw [Nat.sub_add_cancel (by omega : d.e ≤ d.L),reflect_P] at hw
    rw [E₀_eq,hw]
  intro i
  have hi : (E₀ d).eval (reverseNode i) = 0 := by rw [he,reverseNode_zero]
  exact ⟨reverseNode_lt i,hi,center_ratio hd hi⟩

end CriticalFeedback.Dilation.Centered
