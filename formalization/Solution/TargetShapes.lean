module

public import Solution.TranslationDerivative

/-! # Square-variable shapes of the two undisturbed targets -/
public section
noncomputable section
open Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem P_signed (n : ℕ) :
    sqSub (evenPart (P n)) - X*sqSub (oddPart (P n)) = C (sign n)*P n := by
  rw [← negArg_parts,← P_symm]
  simp [dilHom_def,dilate,negArg]

theorem P_even (hn : Even n) : P n = sqSub (evenPart (P n)) := by
  have he := P_signed n
  rw [sign,hn.neg_one_pow,map_one,one_mul] at he
  apply mul_left_cancel₀ (by norm_num : (2:RPoly) ≠ 0)
  linear_combination parts_eq (P n) - he

theorem P_odd (hn : Odd n) : P n = X*sqSub (oddPart (P n)) := by
  have he := P_signed n
  rw [sign,hn.neg_one_pow,map_neg,map_one,neg_one_mul] at he
  apply mul_left_cancel₀ (by norm_num : (2:RPoly) ≠ 0)
  linear_combination parts_eq (P n) + he

namespace Move
variable {d : Size}

theorem J_zero (d : Size) : J d 0 =
    if d.e = 1 then P d.L else sqSub (reverseP (d.L-1)) := by simp [J,reflect_P]

theorem W_zero (d : Size) : W d 0 =
    if d.e = 1 then P (d.L-1) else -sqSub (reverseP d.L) := by simp [W,reflect_P]

theorem direct_shape (hd : d.valid) (hm : d.moving) (ho : d.e = 1) :
    d.L = 2*ell d ∧ J d 0 = P d.L ∧ W d 0 = P (d.L-1) ∧
    E d = evenPart (P d.L) ∧ Q d = oddPart (P (d.L-1)) := by
  have hl := ell_eq hd hm
  simp only [E,Q,J_zero,W_zero,lam_eq hd hm,ho,parity,one_ne_zero,ite_false,ite_true,and_true]
  omega

theorem mixed_shape (hd : d.valid) (hm : d.moving) (ho : d.e ≠ 1) :
    d.e = 0 ∧ d.L = 2*ell d+1 ∧ E d = reverseP (d.L-1) ∧ Q d = -reverseP d.L := by
  have hl := ell_eq hd hm
  have := hd.2.2.1
  have h : d.e = 0 := by omega
  simp only [E,Q,J_zero,W_zero,lam_eq hd hm,h,zero_ne_one,ite_false,parity,
    ite_true,evenPart_sqSub,true_and]
  refine ⟨by omega,?_⟩
  ext i
  simp

theorem shapes (hd : d.valid) (hm : d.moving) :
    J d 0 = sqSub (E d) ∧ W d 0 = X^(lam d)*sqSub (Q d) ∧ IsCoprime (J d 0) (W d 0) := by
  have hp := ell_ge hd
  by_cases ho : d.e = 1
  · obtain ⟨hl,hj,hw,he,hq⟩ := direct_shape hd hm ho
    rw [hj,hw,he,hq,lam_eq hd hm,ho,pow_one]
    exact ⟨P_even (by rw [Nat.even_iff];omega),P_odd (by rw [Nat.odd_iff];omega),
      by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d.L)] using (P_coprime (d.L-1)).symm⟩
  obtain ⟨h,hl,he,hq⟩ := mixed_shape hd hm ho
  rw [J_zero,W_zero,ite_eq_right ho,ite_eq_right ho,he,hq,lam_eq hd hm,h,pow_zero,one_mul]
  refine ⟨rfl,?_,?_⟩
  · exact (map_neg (expand ℝ 2) _).symm
  have hc := (reverseP_sq_coprime (d.L-1)).neg_right
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d.L)] at hc

end Move
end CriticalFeedback.Dilation
