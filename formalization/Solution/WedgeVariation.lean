module

public import Solution.DilationSlope

/-! # Limits of the divided wedge and of its rescaled odd part -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation

@[expose] def bracket (q : ℝ) (f g : RPoly) := f * dilHom q g - g * dilHom q f

theorem bracket_neg (f g : RPoly) :
    bracket (-1) f g = X * (C (-2) * sqSub (evenPart f * oddPart g - evenPart g * oddPart f)) := by
  have hn (p : RPoly) : dilHom (-1) p = negArg p := by simp [dilHom_def,dilate,negArg]
  rw [bracket,hn,hn,negArg_parts,negArg_parts,sqSub_sub,sqSub_mul,sqSub_mul]
  conv_lhs => lhs;lhs;rw [parts_eq f]
  conv_lhs => rhs;lhs;rw [parts_eq g]
  simp only [map_neg,map_ofNat]
  ring

theorem bracket_even (q : ℝ) (f g : RPoly) :
    C (δ q)⁻¹ * evenPart (bracket q f g) =
      evenPart f * slope q (evenPart g) - evenPart g * slope q (evenPart f) +
      C q * X * (oddPart f * slope q (oddPart g) - oddPart g * slope q (oddPart f)) := by
  simp only [bracket,evenPart_sub,evenPart_mul,even_dil,odd_dil,slope]
  ring

variable {v : ℕ → ℝ} {f g : ℕ → RPoly} {p r : RPoly} {h : ℕ}

theorem bracket_grade {q : ℝ} (hp : grade h p) (hr : grade h r) :
    (bracket q p r /ₘ X).natDegree ≤ 2*h := by
  rw [natDegree_divByMonic _ monic_X]
  have hb : grade (↑(2*h:ℕ)) (bracket q p r) := by
    exact (((hp.mul (hr.dilHom q)).sub (hr.mul (hp.dilHom q))).mono (by omega))
  exact (Nat.sub_le _ _).trans (grade_nat.mp hb)

theorem bracket_limit (ht : Tendsto v atTop (𝓝 (-1))) (hf : PolyLimit h f p)
    (hg : PolyLimit h g r) :
    PolyLimit (2*h) (fun i => bracket (v i) (f i) (g i) /ₘ X)
      (C (-2) * sqSub (evenPart p * oddPart r - evenPart r * oddPart p)) := by
  apply CoeffTendsto.in_grade
  · have he := (hf.coeffs.mul (dilate_limit ht hg.coeffs)).sub
      (hg.coeffs.mul (dilate_limit ht hf.coeffs))
    intro j
    simp only [coeff_div_X]
    have hj : Tendsto (fun i => (bracket (v i) (f i) (g i)).coeff (j+1)) atTop
        (𝓝 ((bracket (-1) p r).coeff (j+1))) := he _
    rwa [bracket_neg,coeff_X_mul] at hj
  · filter_upwards [hf.2.1,hg.2.1] with i hi hj
    exact bracket_grade (grade_nat.mpr hi) (grade_nat.mpr hj)

theorem odd_bracket_limit (hq : ∀ i, validQ (v i)) (ht : Tendsto v atTop (𝓝 (-1)))
    (hf : PolyLimit h f p) (hg : PolyLimit h g r) :
    PolyLimit h (fun i => C (δ (v i))⁻¹ * oddPart (bracket (v i) (f i) (g i) /ₘ X))
      ((evenPart p * derivative (evenPart r) - evenPart r * derivative (evenPart p)) -
        X * (oddPart p * derivative (oddPart r) - oddPart r * derivative (oddPart p))) := by
  apply CoeffTendsto.in_grade
  · have h₁ := (hf.coeffs.even.mul (slope_limit hq ht hg.coeffs.even)).sub
      (hg.coeffs.even.mul (slope_limit hq ht hf.coeffs.even))
    have h₂ := (hf.coeffs.odd.mul (slope_limit hq ht hg.coeffs.odd)).sub
      (hg.coeffs.odd.mul (slope_limit hq ht hf.coeffs.odd))
    have he := h₁.add (((CoeffTendsto.const atTop X).C_mul ht).mul h₂)
    have hl : CoeffTendsto atTop (fun i => C (δ (v i))⁻¹ * evenPart (bracket (v i) (f i) (g i)))
        (X * ((evenPart p * derivative (evenPart r) - evenPart r * derivative (evenPart p)) -
          X * (oddPart p * derivative (oddPart r) - oddPart r * derivative (oddPart p)))) := by
      simp_rw [bracket_even]
      convert he using 1
      simp only [map_neg,map_one]
      ring
    intro j
    have hj := hl (j+1)
    rw [coeff_X_mul] at hj
    simp only [coeff_C_mul,coeff_oddPart,coeff_evenPart,coeff_div_X,show 2*(j+1) = 2*j+1+1 by omega]
      at hj ⊢
    exact hj
  · filter_upwards [hf.2.1,hg.2.1] with i hi hj
    have he := bracket_grade (q := v i) (grade_nat.mpr hi) (grade_nat.mpr hj)
    exact (natDegree_C_mul_le _ _).trans ((oddPart_degree _).trans (by omega))

theorem wedgeVariation : WedgeVariation := by
  intro n h q U Z hq ht hu
  exact ⟨fun i j => bracket_limit ht (hu i) (hu j),
    fun i j => odd_bracket_limit hq ht (hu i) (hu j)⟩

end CriticalFeedback.Dilation
