module

public import Solution.InverseField

/-! # Reversal of a single prescribed simple fraction -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
open CriticalFeedback.Dilation (grade_nat dilHom reflect_dilHom)
variable {a K s n m : ℕ} {e : Grades} {v : Core} {x lam : ℝ} {P H : RPoly}

theorem H_reflect (hc : v.c.natDegree ≤ e.g) (hd : (v.D a lam).natDegree ≤ e.M a)
    (hl : lam ≠ 0) :
    v.H e a lam = C (lam^(e.M a)) * reflect (e.g+2*e.M a)
      (v.c * v.D a lam * dilate lam⁻¹ (v.D a lam)) := by
  have he : reflect (e.M a) (dilate lam⁻¹ (v.D a lam)) =
      C ((lam⁻¹)^(e.M a)) * dilate lam (v.barD e a lam) := by
    have ht := reflect_dilHom (inv_ne_zero hl) (grade_nat.mpr hd)
    rw [inv_inv] at ht
    exact ht
  rw [two_mul,← add_assoc,reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add hc hd))
    ((dil_degree _ _).trans hd),reflect_mul _ _ hc hd,he,inv_pow]
  unfold Core.H Core.barC Core.barD
  rw [mul_left_comm (C (lam^_)) (_*_),← mul_assoc (C _) (C _),← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]

theorem inverse_node (hx : x ≠ 0) (χ b : ℝ) (K : ℕ) :
    inverseVar (scalar (-(x^K)*χ*x⁻¹*b) / (tRF - scalar x⁻¹)) =
      scalar (x^K*χ*b) * tRF / (tRF - scalar x) := by
  rw [map_div₀,map_sub,inverse_scalar,inverse_scalar,inverse_var]
  simp only [scalar_mul,scalar_neg,scalar_inv]
  have hn := scalar_ne.mpr hx
  have he : tRF⁻¹ - (scalar x)⁻¹ = -(tRF - scalar x)/(tRF*scalar x) := by
    field_simp [tRF_ne]
    ring
  rw [he,div_div_eq_mul_div,div_neg]
  field_simp [t_sub_ne x]

theorem embed_geom (k : ℕ) (x : ℝ) :
    embed (geomPoly k x) * (tRF - scalar x) = tRF^k - scalar (x^k) := by
  rw [scalar_eq,scalar_eq,tRF,← map_sub,← map_mul,geomPoly_mul,map_sub,map_pow]

theorem inverse_principal (hx : x ≠ 0) (χ b : ℝ) (K s : ℕ) (l : ℝ) :
    scalar l * (tRF^s * inverseVar (scalar (-(x^K)*χ*x⁻¹*b) / (tRF - scalar x⁻¹))) =
      embed (C (l*x^K*χ*b) * geomPoly (s+1) x) +
        scalar (χ * (x^(s+1+K)*l*b)) / (tRF - scalar x) := by
  rw [inverse_node hx,map_mul,← scalar_eq,pow_add]
  simp only [scalar_mul]
  field_simp [t_sub_ne x]
  have he := embed_geom (s+1) x
  rw [pow_succ] at he
  linear_combination -scalar l * scalar (x^K) * scalar χ * scalar b * he

theorem inverse_correction (hx : x ≠ 0) (χ : ℝ) (h : H = C lam * reflect (s+1+K) P)
    (hp : P.natDegree ≤ s+1+K) :
    scalar lam * (tRF^s * (inverseVar (scalar (-(x^K)*χ*x⁻¹) /
      (tRF - scalar x⁻¹)) * inverseVar (embed P))) =
    scalar χ * ((scalar x / tRF)^K * embed H) / (tRF - scalar x) := by
  rw [← mul_one (-(x^K)*χ*x⁻¹),inverse_node hx,mul_one,h,map_mul,← scalar_eq,
    ← inverse_reflect hp,pow_add,pow_succ,div_pow,scalar_mul,scalar_pow]
  field_simp [tRF_ne,t_sub_ne x]

theorem reciprocal_mul (hp : P.natDegree ≤ n) (h : s+1+K=n) (hl : H = C lam * reflect n P)
    (hx : x ≠ 0) (χ : ℝ) :
    scalar lam * (tRF^s * inverseVar
      (scalar (-(x^K)*χ*x⁻¹*P.eval x⁻¹) / (tRF - scalar x⁻¹))) =
      embed (C (lam*x^K*χ*P.eval x⁻¹) * geomPoly (s+1) x) +
      scalar (χ * H.eval x) / (tRF - scalar x) := by
  rw [inverse_principal hx,h,hl,eval_mul,eval_C,eval_bar hp hx,mul_comm (x^n) lam,mul_assoc lam (x^n)]

end CriticalFeedback.Reflection
