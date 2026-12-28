module

public import Solution.HighMultipliers

/-! # Shifting the last list while keeping its highest row fixed -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation.Centered
variable {s : Lists} {x : Sample s} {q : ℝ} {d : Size}

theorem leading_exponent {g K : ℕ} (hg : g ≤ K) :
    ((g+1)*K-(g+1).choose 2)+g = g*K-g.choose 2 + K := by
  have hh : g.choose 2 ≤ g*K := by
    have := choose2_cast g
    have h : (g:ℤ) * g ≤ (g:ℤ)*K := by exact_mod_cast Nat.mul_le_mul_left g hg
    zify
    nlinarith
  rw [Nat.choose_succ_succ,Nat.choose_one_right,add_mul,one_mul]
  change g*K+K-(g+g.choose 2)+g = _
  omega

theorem last_leading (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    let Y := coeffRow x.rows.G s.dG
    let r := s.wGrade+s.g+s.pow
    q^s.g * (baseMat s.f s.g 0 q (nextG q x.rows) Y).det.coeff r =
      q^(TG s) * (common s q x.rows Y).coeff r := by
  dsimp only
  have he := leading_prescribed q (show s.n = s.f+s.g+1 from rfl) hx.1.1 hx.1.2.1 hs.spanG
  apply mul_left_cancel₀ (pow_ne_zero s.dG hq.ne)
  rw [mul_left_comm,he,← mul_assoc,← pow_add,add_comm s.g,leading_exponent hs.2.2.2,
    pow_add,mul_comm (q^(s.g*_ - _)),mul_assoc]
  rfl

theorem high_common (hd : d.valid) {y : Sample (layout d)} (hx : sampleAt (layout d) q y) :
    let s := layout d
    y.σ * (common s q y.rows (coeffRow y.rows.G s.dG)).coeff (s.wGrade+s.g+s.pow) =
      (highRow d q y).coeff (d.L-1) := by
  let s := layout d
  have hb := hd.2.1
  have hl : d.L = s.h-s.g+d.b := ellGrade hd
  have hk : s.dG = s.g+d.b := dG_eq hd
  have hw : s.wGrade = d.L := w_grade hd
  have he := hx.apply (coeffRow y.rows.G s.dG)
  have ht := congrArg (fun p : RPoly => p.coeff (s.wGrade+s.g+s.pow)) he
  rw [coeff_C_mul,coeff_X_pow_mul] at ht
  dsimp only
  rw [← ht,coeffRow,applyV_scaleV,show s.wGrade+s.g = s.h-s.g+s.dG by omega,
    coeff_X_pow_mul,highRow,show d.L-1 = (s.h-s.g)+(d.b-1) by omega,coeff_X_pow_mul]

theorem sign_pred {k : ℕ} (h : 0 < k) : sign (k-1) = -sign k := by
  have he := sign_step (k-1)
  rw [Nat.sub_add_cancel h] at he
  rw [he,neg_neg]

theorem first_ratio (hd : d.valid) (hq : validQ q)
    {y : Sample (layout d)} (hx : sampleAt (layout d) q y) :
    let s := layout d
    let Y := coeffRow y.rows.G s.dG
    (ρ s q y)⁻¹ * (sign s.g*y.σ*y.α/q^s.pow *
      (delMat (s.f-1) s.g q y.rows y.rows.F Y).det.coeff (s.wGrade+s.g+s.pow)) =
      -((highRow d q y).coeff (d.L-1) / q^s.g) := by
  let s := layout d
  have hs := valid hd
  have hn := pow_ne_zero s.g hq.ne
  have ht := high_common hd hx
  dsimp only at ht ⊢
  rw [preceding_del hs.nF,Nat.sub_add_cancel hs.1,coeff_C_mul,sign_mul,sign_pred hs.1,
    ← ht,mul_comm (ρ _ _ _)⁻¹,← div_eq_mul_inv,div_eq_iff (rho_ne hq hx),
    mul_comm _ (ρ _ _ _),← neg_div,← mul_div_assoc,eq_div_iff hn,ρ]
  have he := last_leading hs hq hx
  dsimp only at he
  simp only [div_eq_mul_inv]
  linear_combination -(sign s.f*y.σ*y.α*(q^s.pow)⁻¹*sign s.g^2)*he -
    (sign s.f*y.σ*y.α*(q^s.pow)⁻¹*q^(TG s)*
      (common s q y.rows (coeffRow y.rows.G s.dG)).coeff (s.wGrade+s.g+s.pow))*(sign_sq s.g)

end CriticalFeedback.Dilation.Centered
