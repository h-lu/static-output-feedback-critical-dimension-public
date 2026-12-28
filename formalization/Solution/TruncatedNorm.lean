module

public import Solution.CoreCompact

/-! # Low coefficients and norm bounds under a small dilation -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a n k : ℕ} {e : Grades} {x : Core} {ρ lam : ℝ} {p : RPoly}

theorem trunc_coeff (k : ℕ) (p : RPoly) (i : ℕ) :
    (truncation k p).coeff i = if i ≤ k then p.coeff i else 0 := by
  simp only [truncation,finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  simp

theorem trunc_degree (k : ℕ) (p : RPoly) : (truncation k p).natDegree ≤ k := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [trunc_coeff,ite_eq_right hi.not_ge]

theorem trunc_of_degree (hp : p.natDegree ≤ k) : truncation k p = p := by
  ext i
  rw [trunc_coeff]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem trunc_limit {u : ℕ → RPoly} (hu : CoeffTendsto atTop u p) (k : ℕ) :
    PolyLimit k (fun i => truncation k (u i)) (truncation k p) := by
  refine ⟨trunc_degree _ _,Eventually.of_forall fun _ => trunc_degree _ _,fun j => ?_⟩
  simp only [trunc_coeff]
  split
  · exact hu _
  exact tendsto_const_nhds

theorem coeff_dilate (lam : ℝ) (p : RPoly) (i : ℕ) :
    (dilate lam p).coeff i = lam^i*p.coeff i := coeff_dilHom lam p i

theorem trunc_le_dilation (hρ : 0 ≤ ρ) (hu : ρ ≤ 1) (k : ℕ) (p : RPoly) :
    ρ^k * coeffNorm (truncation k p) ≤ coeffNorm (dilate ρ p) := by
  apply le_of_sq_le_sq _ (coeffNorm_nonneg _)
  rw [mul_pow,coeffNorm_sq ((trunc_degree k p).trans (le_max_left k p.natDegree)),
    coeffNorm_sq ((dil_degree ρ p).trans (le_max_right k p.natDegree)),coeffDot,coeffDot,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_dilate,trunc_coeff]
  split
  next hi =>
    have he := pow_le_pow_of_le_one hρ hu hi
    rw [← sq,← sq (ρ^i * _),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (sq_nonneg _)
  rw [mul_zero,mul_zero];exact mul_self_nonneg _

theorem Core.ok.low_nonzero (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0) :
    truncation e.gap (x.barD e a lam) ≠ 0 := by
  have hd := (hx.DY_ne ha hg hl).1
  have hb := hx.D_bound ha lam
  obtain ⟨hp,_,ht⟩ := hx.degrees ha hg hl
  have he := (hg.basis_bounds ha).2.2.1
  let i := e.M a - (x.D a lam).natDegree
  have hi : i ≤ e.gap := by unfold i;omega
  intro hz
  apply leadingCoeff_ne_zero.mpr hd
  have hh := congrArg (fun p : RPoly => p.coeff i) hz
  simpa only [trunc_coeff,ite_eq_left hi,Core.barD,coeff_reflect,
    revAt_le (show i ≤ e.M a from Nat.sub_le _ _),show e.M a-i = (x.D a lam).natDegree by
      unfold i;omega,coeff_natDegree,coeff_zero] using hh

theorem Core.ok.lower_T (hx : x.ok e) (hρ : 0 ≤ ρ) (hu : ρ ≤ 1) (a : ℕ) (lam : ℝ) :
    coeffNorm (truncation e.gap (x.barD e a lam))^2 * ρ^(e.g+4*e.ℓ+4) ≤ x.T e a lam ρ := by
  have hc := trunc_le_dilation hρ hu e.g (x.barC e)
  rw [Core.barC,trunc_of_degree (natDegree_reflect_le.trans (max_le le_rfl hx.c_bound)),
    reflect_norm hx.c_bound,hx.2.2.2.2.1,mul_one] at hc
  have hd := trunc_le_dilation hρ hu e.gap (x.barD e a lam)
  have hh := mul_le_mul hc (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hρ _) (coeffNorm_nonneg _))
    hd 2) (sq_nonneg _) (coeffNorm_nonneg _)
  rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,
    show e.g+e.gap*2 = e.g+4*e.ℓ+4 by unfold Grades.gap;omega,mul_comm] at hh
  exact hh

end CriticalFeedback.Reflection
