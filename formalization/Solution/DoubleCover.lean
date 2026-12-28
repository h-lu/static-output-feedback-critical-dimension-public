module

public import Solution.CoverPairs
public import Solution.GraphPresentation

/-! # Powers and alternating pairs on the two sheets -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

theorem power_pull (j : ℕ) :
    t^(j+1) = pullHom (P (j+1)) + t⁻¹ * pullHom (P j) := by
  induction j with
  | zero => simp [P,cover]
  | succ j ih =>
    rw [pow_succ _ (j+1),ih,P,map_add,map_mul,pullHom_X,cover]
    linear_combination pullHom (P j) * inv_mul_cancel₀ t_ne

theorem swap_pull (p : RPoly) : swapHom (pullHom p) = pullHom p := by
  rw [← cover_embed,swap_fixed]

theorem power_gap (j : ℕ) :
    t^(j+1) - swapHom t^(j+1) = (t-swapHom t) * pullHom (P j) := by
  have h := congrArg swapHom (power_pull j)
  rw [map_pow,map_add,map_mul,swap_pull,swap_pull,map_inv₀] at h
  rw [h,power_pull,swap_t,inv_neg,inv_inv]
  ring

theorem power_cross {i j : ℕ} (h : i < j) :
    t^i * swapHom (t^j) - swapHom (t^i) * t^j =
      (swapHom t-t) * coverHom (sg i * embed (P (j-i-1))) := by
  let n := j-i-1
  have he : j = i+(n+1) := by unfold n;omega
  have hs : coverHom (sg i) = (-1)^i := by rw [sg,cover_real,sign,map_pow,map_neg,map_one]
  rw [map_mul,hs,cover_embed,map_pow,map_pow]
  change _ = _ * (_ * pullHom (P n))
  conv_lhs => rw [he,pow_add,pow_add]
  calc
    _ = -((t * swapHom t)^i * (t^(n+1) - swapHom t^(n+1))) := by rw [mul_pow];ring
    _ = _ := by rw [norm_t,power_gap];ring

theorem cross_powers {i j : ℕ} {a b c d : RF} (h : i < j)
    (hx : t^i = pairValue a b) (hy : t^j = pairValue c d) :
    a*d - b*c = sg i * embed (P (j-i-1)) := by
  have he := power_cross h
  rw [hx,hy,pair_cross] at he
  exact coverHom.injective (mul_left_cancel₀ (sub_ne_zero.mpr (sub_ne_zero.mp diff_ne).symm) he)

theorem doubleCover : DoubleCover :=
  ⟨cover_nonsquare,pair_basis,power_pull,fun _ _ _ _ _ _ => cross_powers⟩

end CriticalFeedback.Dilation
