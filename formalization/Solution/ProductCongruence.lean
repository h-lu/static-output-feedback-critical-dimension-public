module

public import Solution.ChartRings
public import Solution.HighLaw

/-! # Replacing a reversed rational function by its polynomial correction -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
open CriticalFeedback.Dilation (RGrade)
variable {k : ℕ} {b c p D H W Y : RPoly} {lam α β : ℝ} {F Z f g : RF} {S : StableRing}

theorem stretch_poly (hl : lam ≠ 0) (p : RPoly) :
    stretch lam (embed p) = embed (dilate lam p) := by rw [stretch_eq hl,stretch_embed];rfl

theorem shifted_factor (hl : lam ≠ 0) (h : H = c * D * dilate lam D) :
    D ∣ H ∧ D ∣ dilate lam⁻¹ H := by
  rw [h]
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,?_⟩
  change D ∣ Dilation.dilHom lam⁻¹ (_ * Dilation.dilHom lam D)
  rw [map_mul,Dilation.dilHom_inv hl]
  exact dvd_mul_left _ _

theorem product_congruence (hl : lam ≠ 0)
    (h : H = c * D * dilate lam D) (hg : g ∈ S.ring)
    (hf : F = embed b + embed H * g) (hz : Z ∈ S.ring)
    (he : scalar α * F * stretch lam⁻¹ F * embed W - scalar β * embed Y = embed D * Z) :
    ∃ q ∈ S.ring, embed (C α * b * dilate lam⁻¹ b * W - C β * Y) = embed D * q := by
  obtain ⟨⟨l,hl'⟩,⟨r,hr⟩⟩ := shifted_factor hl h
  have h₁ : F = embed b + embed D * (embed l*g) := by rw [hf,hl',map_mul,mul_assoc]
  have h₂ : stretch lam⁻¹ F =
      embed (dilate lam⁻¹ b) + embed D * (embed r*stretch lam⁻¹ g) := by
    rw [hf,stretch_eq (inv_ne_zero hl),map_add,map_mul,← stretch_eq (inv_ne_zero hl),
      stretch_poly (inv_ne_zero hl),stretch_poly (inv_ne_zero hl),hr,map_mul,mul_assoc]
  have ht := S.ring.mul_mem (S.poly l) hg
  have hu := S.ring.mul_mem (S.poly r) (S.moved (inv_ne_zero hl) hg)
  have hv : F ∈ S.ring := hf.symm ▸ S.ring.add_mem (S.poly b) (S.ring.mul_mem (S.poly H) hg)
  refine ⟨Z - scalar α * (F * (embed r*stretch lam⁻¹ g) +
      (embed l*g)*embed (dilate lam⁻¹ b)) * embed W,?_,?_⟩
  · exact S.ring.sub_mem hz (S.ring.mul_mem (S.ring.mul_mem (S.real _)
      (S.ring.add_mem (S.ring.mul_mem hv hu) (S.ring.mul_mem ht (S.poly _)))) (S.poly _))
  rw [map_sub,map_mul,map_mul,map_mul,map_mul,← scalar_eq,← scalar_eq]
  rw [h₂,h₁] at he
  rw [h₁]
  linear_combination he

theorem away_inverse (p : RPoly) : inverseVar (embed p) ∈ awayZero.ring := by
  refine ⟨p.natDegree,reflect p.natDegree p,?_⟩
  rw [map_pow]
  exact inverse_reflect le_rfl

theorem away_div_pow (p : RPoly) (k : ℕ) : embed p / tRF^k ∈ awayZero.ring := by
  refine ⟨k,p,?_⟩
  rw [map_pow,← show tRF = embed X from rfl,mul_div_cancel₀ _ (pow_ne_zero _ tRF_ne)]

theorem atZero_inverse (hb : b.natDegree = k) (hn : b ≠ 0)
    (hf : RGrade ((k:ℤ)-1) (embed b*f)) : inverseVar f / tRF ∈ atZero.ring := by
  obtain ⟨u,hu,he⟩ := hf
  by_cases hk : k = 0
  · have hz := hu.resolve_right (by omega)
    have hf' : f = 0 := (mul_eq_zero.mp (he.symm.trans (by rw [hz,map_zero]))).resolve_left
      (embed_ne_zero.mpr hn)
    rw [hf',map_zero,zero_div];exact atZero.ring.zero_mem
  have ht : u.natDegree ≤ k-1 := Dilation.grade_nat.mp (hu.mono (by omega))
  have hv : (reflect k b).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega),Nat.sub_zero,← hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  suffices HasDen (reflect k b) (inverseVar f / tRF) from ⟨_,this.atPoint hv⟩
  refine ⟨reflect (k-1) u,?_⟩
  rw [← inverse_reflect hb.le,← inverse_reflect ht,he,map_mul]
  have hpow : tRF^k = tRF^(k-1)*tRF := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hpow]
  field_simp [tRF_ne]

end CriticalFeedback.Reflection
