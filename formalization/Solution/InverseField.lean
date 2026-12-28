module

public import Solution.ChartDivision

/-! # Reciprocal substitution on rational functions and polynomial evaluations -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
variable {k : ℕ} {p : RPoly} {x lam : ℝ}

theorem scalar_inv (x : ℝ) : scalar x⁻¹ = (scalar x)⁻¹ := map_inv₀ (algebraMap ℝ RF) x
theorem scalar_pow (x : ℝ) (k : ℕ) : scalar (x^k) = (scalar x)^k := map_pow (algebraMap ℝ RF) _ _
theorem scalar_mul (x y : ℝ) : scalar (x*y) = scalar x * scalar y := map_mul (algebraMap ℝ RF) _ _
theorem scalar_neg (x : ℝ) : scalar (-x) = - scalar x := map_neg (algebraMap ℝ RF) _

theorem inverse_var : inverseVar tRF = tRF⁻¹ := Bridge.inverseVar_t
theorem inverse_scalar (x : ℝ) : inverseVar (scalar x) = scalar x := Bridge.inverseVar_real x

theorem field_ext {F G : RF →+* RF} (h : ∀ x, F (scalar x) = G (scalar x))
    (ht : F tRF = G tRF) : F = G := by
  have he : F.comp embed = G.comp embed :=
    Polynomial.ringHom_ext (fun x => by simpa only [scalar_eq,RingHom.comp_apply] using h x) ht
  ext f : 1
  have hh (p : RPoly) : F (embed p) = G (embed p) := DFunLike.congr_fun he p
  rw [← show embed f.num / embed f.denom = f from RatFunc.num_div_denom f,
    map_div₀,map_div₀,hh,hh]

theorem inverse_stretch (hl : lam ≠ 0) (f : RF) :
    inverseVar (stretch lam f) = stretchHom (inv_ne_zero hl) (inverseVar f) := by
  have he : inverseVar.comp (stretchHom hl) = (stretchHom (inv_ne_zero hl)).comp inverseVar := by
    apply field_ext
    · intro x
      simp only [RingHom.comp_apply,stretch_scalar,inverse_scalar]
    simp only [RingHom.comp_apply,stretch_var,inverse_var,map_mul,inverse_scalar,map_inv₀,
      scalar_inv,mul_inv,inv_inv]
  rw [stretch_eq hl]
  exact DFunLike.congr_fun he f

theorem reciprocal_eq (k : ℕ) (f : RF) : reciprocal k f = tRF^k * inverseVar f := by
  rw [← Bridge.subst_inverse]
  exact mul_div_assoc _ _ _

theorem inverse_reflect (hp : p.natDegree ≤ k) :
    tRF^k * inverseVar (embed p) = embed (reflect k p) := by
  rw [Bridge.inverseVar_embed]
  exact Bridge.eval_reflected _ hp

theorem reciprocal_poly (hp : p.natDegree ≤ k) :
    reciprocal k (embed p) = embed (reflect k p) := by rw [reciprocal_eq,inverse_reflect hp]

theorem eval_bar (hp : p.natDegree ≤ k) (hx : x ≠ 0) :
    (reflect k p).eval x = x^k * p.eval x⁻¹ := by
  let := invertibleOfNonzero hx
  have he := eval₂_reflect_mul_pow (RingHom.id ℝ) x k (reflect k p)
    (natDegree_reflect_le.trans (max_le le_rfl hp))
  rw [reflect_reflect,invOf_eq_inv,mul_comm] at he
  exact he.symm

theorem eval_dilate (x lam : ℝ) (p : RPoly) :
    (dilate lam p).eval x = p.eval (lam*x) := by
  rw [dilate,eval_comp,eval_mul,eval_C,eval_X]

theorem H_eval {a : ℕ} {e : Grades} {v : Core}
    (hc : v.c.natDegree ≤ e.g) (hd : (v.D a lam).natDegree ≤ e.M a)
    (hl : lam ≠ 0) (hx : x ≠ 0) :
    (v.H e a lam).eval x = x^(e.g+2*e.M a) * lam^(e.M a) *
      (v.c * v.D a lam * dilate lam⁻¹ (v.D a lam)).eval x⁻¹ := by
  rw [Core.H,eval_mul,eval_mul,eval_dilate,Core.barC,Core.barD,eval_bar hc hx,
    eval_bar hd hx,eval_bar hd (mul_ne_zero hl hx),eval_mul,eval_mul,eval_dilate,mul_inv,
    mul_pow,pow_add,pow_mul']
  ring

end CriticalFeedback.Reflection
