module

public import Solution.StackSubst
public import Support.Cofactor

/-! # The involution over the double cover and its discriminant -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

@[expose] def flipHom := twisted (show (-1 : ℝ) ≠ 0 by norm_num) 0 1

theorem flip_as_twist : flipRat = twist (-1) 0 1 := by
  funext r
  simp [flipRat,twist,φ,t]

theorem flip_as_hom : flipRat = flipHom := by rw [flip_as_twist,flipHom,twist_eq]

theorem flip_t : flipHom t = -t := by
  rw [t,flipHom,twisted_embed]
  simp [φ]

theorem flip_real (a : ℝ) : flipHom (algebraMap ℝ RF a) = algebraMap ℝ RF a := by
  rw [← embed_C,flipHom,twisted_embed,C_comp]

@[expose] def swapHom : RF →+* RF := inverseVar.comp flipHom

theorem swap_t : swapHom t = -t⁻¹ := by
  rw [swapHom,RingHom.comp_apply,flip_t,map_neg,inverseVar_t]

theorem swap_real (a : ℝ) : swapHom (algebraMap ℝ RF a) = algebraMap ℝ RF a := by
  rw [swapHom,RingHom.comp_apply,flip_real,inverseVar_real]

theorem swap_cover : swapHom cover = cover := by
  rw [cover,map_sub,map_inv₀,swap_t,inv_neg,inv_inv,sub_neg_eq_add,add_comm,sub_eq_add_neg]

theorem swap_fixed (a : RF) : swapHom (coverHom a) = coverHom a := by
  have he : swapHom.comp pullHom = pullHom :=
    Polynomial.ringHom_ext (by intro z;rw [RingHom.comp_apply,pullHom_C,swap_real])
      (by rw [RingHom.comp_apply,pullHom_X,swap_cover])
  induction a using RatFunc.induction_on with
  | f p q _ =>
    change swapHom (coverHom (embed p / embed q)) = coverHom (embed p / embed q)
    rw [map_div₀,map_div₀,cover_embed,cover_embed,← RingHom.comp_apply,he,
      ← RingHom.comp_apply,he]

theorem swap_twice_t : swapHom (swapHom t) = t := by
  rw [swap_t,map_neg,map_inv₀,swap_t,inv_neg,inv_inv,neg_neg]

theorem trace_t : t + swapHom t = cover := by rw [swap_t,cover,sub_eq_add_neg]

theorem norm_t : t * swapHom t = -1 := by rw [swap_t,mul_neg,mul_inv_cancel₀ t_ne]

theorem quadratic_t : t^2 = 1 + cover * t := by
  rw [cover,sub_mul,inv_mul_cancel₀ t_ne,sq];ring

theorem diff_ne : t - swapHom t ≠ 0 := by
  have hn : (X^2 + 1 : RPoly) ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    simp at this
  intro h
  have he : t^2+1 = 0 := by
    have := norm_t
    rw [← sub_eq_zero.mp h] at this
    rw [sq,this,neg_add_cancel]
  exact embed_ne_zero.mpr hn (by rw [map_add,map_one,map_pow];exact he)

theorem cover_nonsquare (a : RF) : a^2 ≠ t^2 + 4 := by
  intro ha
  have he : coverHom a ^ 2 = (t-swapHom t)^2 := by
    rw [← map_pow,ha,map_add,map_pow,cover_t,← trace_t,map_ofNat]
    linear_combination 4 * norm_t
  have hz : ∃ b, coverHom b = t - swapHom t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact ⟨a,h⟩
    exact ⟨-a,by rw [map_neg,h,neg_neg]⟩
  obtain ⟨b,hb⟩ := hz
  have hs := swap_fixed b
  rw [hb,map_sub,swap_twice_t,← neg_sub t (swapHom t)] at hs
  exact diff_ne (neg_eq_self.mp hs)

end CriticalFeedback.Dilation
