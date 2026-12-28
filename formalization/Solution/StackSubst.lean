module

public import Solution.PrefixIdentity
public import Support.GraphPlane

/-! # Substitutions on the whole rational function field -/

public section
noncomputable section
open Matrix Polynomial
open scoped nonZeroDivisors
namespace CriticalFeedback.Dilation

variable {q : ℝ}

theorem regularSubst (f : RPoly →+* RF) (h : Function.Injective f) :
    RPoly⁰ ≤ RF⁰.comap f := by
  intro x hx
  change f x ∈ RF⁰
  rw [mem_nonZeroDivisors_iff_ne_zero] at hx ⊢
  exact (map_ne_zero_iff f h).mpr hx

@[expose] def coverHom : RF →+* RF :=
  RatFunc.liftRingHom pullHom (regularSubst _ pull_injective)

theorem subst_cover : Bridge.subst cover = coverHom := by
  funext r
  exact (RatFunc.liftRingHom_apply _ (regularSubst _ pull_injective) r).symm

theorem cover_embed (p : RPoly) : coverHom (embed p) = pullHom p :=
  RatFunc.liftRingHom_algebraMap _ (regularSubst _ pull_injective) _

theorem cover_real (a : ℝ) : coverHom (algebraMap ℝ RF a) = algebraMap ℝ RF a := by
  rw [← embed_C,cover_embed,embed_C]
  exact eval₂_C _ _

theorem cover_t : coverHom Bridge.t = cover := by
  rw [Bridge.t,cover_embed]
  exact eval₂_X (algebraMap ℝ RF) cover

theorem affine_back (hq : q ≠ 0) (c : ℝ) (j : ℕ) :
    (φ q c j).comp (φ q⁻¹ c j) = X := by
  rw [φ,add_comp,C_comp,mul_comp,C_comp,sub_comp,X_comp,C_comp,φ,add_sub_cancel_left,
    ← mul_assoc,← map_mul,← mul_pow,mul_inv_cancel₀ hq,one_pow,map_one,one_mul,
    add_sub_cancel]

theorem affine_injective (hq : q ≠ 0) (c : ℝ) (j : ℕ) :
    Function.Injective (compRingHom (φ q c j)) := by
  have h (p : RPoly) : (p.comp (φ q c j)).comp (φ q⁻¹ c j) = p := by
    rw [comp_assoc,affine_back hq,comp_X]
  exact Function.LeftInverse.injective (g := fun p : RPoly => p.comp (φ q⁻¹ c j)) h

@[expose] def twisted (hq : q ≠ 0) (c : ℝ) (j : ℕ) : RF →+* RF :=
  RatFunc.liftRingHom (embed.comp (compRingHom (φ q c j)))
    (regularSubst _ (embed_injective.comp (affine_injective hq c j)))

theorem twisted_embed (hq : q ≠ 0) (c : ℝ) (j : ℕ) (f : RPoly) :
    twisted hq c j (embed f) = embed (f.comp (φ q c j)) :=
  RatFunc.liftRingHom_algebraMap (embed.comp (compRingHom (φ q c j))) (regularSubst _
    (embed_injective.comp (affine_injective hq c j))) _

theorem twist_eq (hq : q ≠ 0) (c : ℝ) (j : ℕ) : twist q c j = twisted hq c j := by
  funext r
  have h (p : RPoly) :
      p.eval₂ (algebraMap ℝ RF) (embed (φ q c j)) = embed (p.comp (φ q c j)) := by
    rw [← Bridge.eval_t (p.comp _),eval₂_comp,Bridge.eval_t]
  rw [twist,Bridge.subst,h,h]
  exact (RatFunc.liftRingHom_apply (embed.comp (compRingHom (φ q c j))) (regularSubst _
    (embed_injective.comp (affine_injective hq c j))) r).symm

theorem twist_embed (hq : q ≠ 0) (c : ℝ) (j : ℕ) (f : RPoly) :
    twist q c j (embed f) = embed (f.comp (φ q c j)) := by
  rw [twist_eq hq,twisted_embed]

theorem twist_real (hq : q ≠ 0) (c : ℝ) (j : ℕ) (a : ℝ) :
    twist q c j (algebraMap ℝ RF a) = algebraMap ℝ RF a := by
  rw [← embed_C,twist_embed hq,C_comp]

theorem twist_zero (hq : q ≠ 0) (c : ℝ) (r : RF) : twist q c 0 r = r := by
  induction r using RatFunc.induction_on with
  | f f g _ =>
    change twist q c 0 (embed f / embed g) = _
    rw [twist_eq hq,map_div₀,twisted_embed,twisted_embed]
    simp [φ,embed]

theorem twist_succ (hq : q ≠ 0) (c : ℝ) (j : ℕ) (r : RF) :
    twist q c 1 (twist q c j r) = twist q c (j+1) r := by
  induction r using RatFunc.induction_on with
  | f f g _ =>
    change twist q c 1 (twist q c j (embed f / embed g)) =
      twist q c (j+1) (embed f / embed g)
    simp only [twist_eq hq,map_div₀,twisted_embed,comp_assoc,φ_comp]

end CriticalFeedback.Dilation
