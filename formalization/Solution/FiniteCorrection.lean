module

public import Solution.ChartDenominators

/-! # The two expansions of the finite divisibility correction -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {J' a : ℕ} {D : Nodes J'} {p c u W₀ : RPoly} {f w Z : RF} {lam β : ℝ}
  {l : Leading} {e : Grades} {U : Row}

@[expose] def finiteDiff (lam : ℝ) (f : RF) (u W₀ p : RPoly) :=
  (f * stretch lam f - embed (u * dilate lam u)) * embed W₀ / (scalar lam * embed p)

theorem dilate_undo (hl : lam ≠ 0) (p : RPoly) : dilate lam (dilate lam⁻¹ p) = p := by
  change dilHom lam (dilHom lam⁻¹ p) = p
  rw [dilHom_mul,inv_mul_cancel₀ hl,dilHom_one]

theorem diff_expansions (hl : lam ≠ 0) (hp : p ≠ 0)
    (hu : embed u = f - r₀ D * embed (c * p * dilate lam⁻¹ p)) :
    finiteDiff lam f u W₀ p = embed W₀ / scalar lam *
      (embed (c * dilate lam⁻¹ p) * r₀ D * stretch lam f +
       embed (u * dilate lam c * dilate lam p) * stretch lam (r₀ D)) ∧
    finiteDiff lam f u W₀ p = embed W₀ / scalar lam *
      (embed (c * dilate lam⁻¹ p) * r₀ D * embed (dilate lam u) +
       embed (dilate lam c * dilate lam p) * f * stretch lam (r₀ D)) := by
  have hf := (eq_sub_iff_add_eq.mp hu).symm
  have ht : stretch lam f =
      embed (dilate lam u) + stretch lam (r₀ D)*embed (dilate lam c * dilate lam p * p) := by
    rw [hf,stretch_eq hl,map_add,map_mul,stretch_embed,stretch_embed,map_mul (dilHom lam),map_mul (dilHom lam)]
    change _ + _ * embed (dilate lam c * dilate lam p * dilate lam (dilate lam⁻¹ p)) = _
    rw [dilate_undo hl];rfl
  unfold finiteDiff
  rw [ht,hf]
  simp only [map_mul]
  constructor <;> field_simp [scalar_ne.mpr hl,embed_ne_zero.mpr hp] <;> ring

theorem diff_den (hl : lam ≠ 0) (hp : p ≠ 0)
    (hu : embed u = f - r₀ D * embed (c * p * dilate lam⁻¹ p)) (W₀ : RPoly) :
    HasDen (bothProduct D lam) (finiteDiff lam f u W₀ p) := by
  rw [(diff_expansions hl hp hu).1,div_eq_mul_inv,
    show (scalar lam)⁻¹ = embed (C lam⁻¹) by rw [← scalar_eq,scalar,scalar,map_inv₀],← map_mul]
  apply HasDen.left
  exact ((HasDen.both hl ((r₀_den _).left _) (rf_den hu))).add
    (HasDen.both hl (HasDen.poly _ _) (r₀_den _))

theorem reduced_equation (hl : lam ≠ 0) (hc : common lam l.P e c U W₀)
    (hs : ScalarData a D lam l w Z β) :
    let f := embed c * w
    f * stretch lam f * embed W₀ / scalar lam =
      scalar β * embed (Ypoly a lam l.h l.k) - Z * embed (Dpoly a lam l.h l.k) := by
  dsimp only
  rw [← hs.2.1,hc.2.2.2.2.2.2.1,map_mul,map_mul,stretch_eq hl,map_mul,stretch_embed]
  change (embed c*w) * (embed (dilate lam c)*stretchHom hl w) * _ / _ = _
  ring

theorem finite_dvd {Y : RPoly} (hl : lam ≠ 0) (hp : p ≠ 0)
    (hf : f * stretch lam f * embed W₀ / scalar lam = scalar β * embed Y - Z * embed p)
    (hv : ∃ v, Z + finiteDiff lam f u W₀ p = embed v) :
    finiteDiv lam β p Y W₀ u := by
  obtain ⟨v,hv⟩ := hv
  refine ⟨-v,embed_injective ?_⟩
  rw [map_sub,map_mul,map_mul,map_mul,map_mul,map_mul,map_neg,← hv,
    ← scalar_eq,← scalar_eq,show scalar lam⁻¹ = (scalar lam)⁻¹ from map_inv₀ (algebraMap ℝ RF) _]
  rw [finiteDiff,map_mul]
  have he := (div_eq_iff (scalar_ne.mpr hl)).mp hf
  field_simp [scalar_ne.mpr hl,embed_ne_zero.mpr hp]
  linear_combination he

end CriticalFeedback.Reflection
