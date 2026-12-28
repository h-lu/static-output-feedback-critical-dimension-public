module

public import Solution.ProductCongruence

/-! # Reversal of the product equation at its assigned grades -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
variable {s j m : ℕ} {lam β : ℝ} {Y D W : RPoly} {f Z : RF}

theorem reverse_multiplier (s m : ℕ) (hl : lam ≠ 0) :
    scalar (lam^((s:ℤ)-1-2*(m:ℤ))) =
      (scalar lam)^s / scalar lam / ((scalar lam)^m)^2 := by
  rw [zpow_sub₀ hl,zpow_sub₀ hl,zpow_natCast,zpow_one,mul_comm (2:ℤ),
    zpow_mul,zpow_natCast,zpow_ofNat,scalar,map_div₀,map_div₀,map_pow,map_pow,map_pow]
  rfl

theorem stretch_reciprocal (hl : lam ≠ 0) (s m : ℕ) (f : RF) :
    stretch lam⁻¹ (scalar (lam^m) * reciprocal s f) =
    (scalar lam)^m * ((scalar lam)⁻¹*tRF)^s * inverseVar (stretch lam f) := by
  rw [reciprocal_eq,stretch_eq (inv_ne_zero hl),map_mul,map_mul,stretch_scalar,map_pow,
    stretch_var,scalar_inv,scalar_pow,inverse_stretch hl,mul_assoc]

theorem reverse_product (hl : lam ≠ 0) (hj : 2*s+j = m-1) (hw : W.natDegree ≤ j) (f : RF) :
    let F := scalar (lam^m) * reciprocal s f
    scalar (lam^((s:ℤ)-1-2*(m:ℤ))) * F * stretch lam⁻¹ F * embed (reflect j W) =
      tRF^(m-1) * inverseVar (f * stretch lam f * embed W / scalar lam) := by
  dsimp only
  rw [stretch_reciprocal hl,reverse_multiplier s m hl,reciprocal_eq,scalar_pow,← inverse_reflect hw,
    map_div₀,map_mul,map_mul,inverse_scalar,← hj,pow_add,pow_mul',mul_pow,inv_pow]
  field_simp [scalar_ne.mpr hl]

theorem reverse_scalar (hl : lam ≠ 0) (hm : 1 ≤ m) (hj : 2*s+j = m-1)
    (hw : W.natDegree ≤ j) (hy : Y.natDegree ≤ m-1) (hd : D.natDegree ≤ m)
    (hf : f*stretch lam f * embed W / scalar lam = scalar β * embed Y - Z*embed D) :
    let F := scalar (lam^m) * reciprocal s f
    scalar (lam^((s:ℤ)-1-2*(m:ℤ))) * F * stretch lam⁻¹ F * embed (reflect j W) -
      scalar β * embed (reflect (m-1) Y) = embed (reflect m D) * (-(inverseVar Z / tRF)) := by
  dsimp only
  rw [reverse_product hl hj hw,hf,map_sub,map_mul,map_mul,inverse_scalar,
    ← inverse_reflect hy,← inverse_reflect hd]
  have ht : tRF^m = tRF^(m-1)*tRF := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [ht]
  field_simp [tRF_ne]
  ring

end CriticalFeedback.Reflection
