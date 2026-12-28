module

public import Solution.LastInterpolation

/-! # Cancellation of the product of the dilation differences -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation.Centered
variable {s : Lists} {x : Sample s} {q : ℝ}

theorem last_value (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    let r := s.jGrade+s.f+s.pow
    (shiftRows (s.f+1) q x.rows).det.coeff r =
      (baseMat (s.f+1) (s.g-1) 0 q (nextG q x.rows) (coeffRow x.rows.G s.dG)).det.coeff r *
        ∏ i ∈ range (s.g-1), (q^(i+1)-1) := by
  have hn : s.n = s.f+1+(s.g-1)+1 := by have := hs.nG;omega
  have he := last_interpolation hn hq hx.1.1 hx.1.2.1
    ((Nat.sub_le _ _).trans hs.2.2.2) (by rw [Nat.sub_add_cancel hs.2.1];exact hs.spanF :
      spanGrade s.dF s.dG (s.f+1) (s.g-1+1) = ((s.jGrade+s.f+s.pow:ℕ):ℤ))
  have ha : (∏ i ∈ range (s.g-1), (1-q^(i+1))) =
      sign (s.g-1)*∏ i ∈ range (s.g-1), (q^(i+1)-1) := by
    rw [sign]
    rw [show (-1:ℝ)^(s.g-1) = ∏ _i ∈ range (s.g-1), (-1:ℝ) by simp,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [ha,mul_left_comm _ (sign _)] at he
  exact mul_left_cancel₀ (show sign (s.g-1) ≠ 0 from pow_ne_zero _ (by norm_num)) he

theorem second_raw (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    (hj : x.J.coeff s.jGrade = 1) :
    let Y := coeffRow x.rows.G s.dG
    let r := s.jGrade+s.f+s.pow
    x.σ * (delMat s.f (s.g-1) q x.rows x.rows.F Y).det.coeff r *
      (∏ i ∈ range (s.g-1), (q^(i+1)-1)) = -(sign s.f * x.α) := by
  have he := common_top hx hj
  rw [common_F_eq,shiftRows_eq,coeff_C_mul,last_value hs hq hx] at he
  dsimp only
  rw [preceding_del hs.nG,coeff_C_mul,sign_mul,sign_pred hs.2.1,← he]
  ring

theorem second_ratio (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    (hj : x.J.coeff s.jGrade = 1) :
    let Y := coeffRow x.rows.G s.dG
    (ρ s q x)⁻¹ * (x.σ*x.β/q^s.pow *
      (delMat s.f (s.g-1) q x.rows x.rows.F Y).det.coeff (s.jGrade+s.f+s.pow)) =
      -(μ s q x * q^(s.g.choose 2) / q^(TG s) * (q^s.g-1)) := by
  have he := second_raw hs hq hx hj
  have hb : x.β = μ s q x * (q^(s.g.choose 2) *
      ((q^s.g-1)*∏ j ∈ range (s.g-1), (q^(j+1)-1))) := by
    rw [← factors_split hs.2.1,μ,div_mul_cancel₀ _ (factors_ne hq s.g)]
  dsimp only at he ⊢
  rw [mul_comm (ρ _ _ _)⁻¹,← div_eq_mul_inv,div_eq_iff (rho_ne hq hx),ρ,hb]
  have hn := pow_ne_zero (TG s) hq.ne
  have hp := pow_ne_zero s.pow hq.ne
  field_simp
  linear_combination (μ s q x * q^(s.g.choose 2) * (q^s.g-1))*he

end CriticalFeedback.Dilation.Centered
