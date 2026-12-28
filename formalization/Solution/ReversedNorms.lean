module

public import Solution.BivariateLimits

/-! # Norms and the evaluation scalar under reversal -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n d : ℕ} {U : Vec n}

theorem reflect_norm_sq {f : RPoly} (hf : grade d f) : coeffNorm (reflect d f)^2 = coeffNorm f^2 := by
  have he := grade_nat.mp hf
  rw [coeffNorm_sq (natDegree_reflect_le.trans (max_le le_rfl he)),coeffNorm_sq he,coeffDot,coeffDot,
    ← sum_range_reflect (fun i => f.coeff i*f.coeff i)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [coeff_reflect,revAt_le (by omega),Nat.add_sub_cancel]

theorem reflect_normV (hu : gradeV d U) : normV (reflect d ∘ U) = normV U := by
  apply (sq_eq_sq₀ (normV_nonneg _) (normV_nonneg _)).mp
  rw [normV_sq,normV_sq]
  exact sum_congr rfl fun i _ => reflect_norm_sq (hu i)

theorem isometry.reflect (h : isometry U) (hu : gradeV d U) :
    isometry (Polynomial.reflect d ∘ U) := by
  intro x
  have he := reflect_applyV hu (show gradeV (↑(0:ℕ)) (constV x) from grade_constV _)
  have hx : Polynomial.reflect 0 ∘ constV x = constV x := by
    funext i;simp [constV,reflect_C]
  rw [hx,add_zero] at he
  rw [← he,← h]
  exact reflect_norm_sq (by simpa using hu.apply (grade_constV x))

namespace Centered
variable {s : Lists} {q : ℝ}

@[expose] def reverseFactor (s : Lists) (q : ℝ) :=
  ((q^s.g)^s.g*q^(s.g.choose 2)) / (sign s.g * (q^s.g)^s.dG)

theorem inv_factors (hq : validQ q) (g : ℕ) :
    (∏ j ∈ range g, ((q⁻¹)^g-(q⁻¹)^j))*((q^g)^g*q^(g.choose 2)) =
      sign g * ∏ j ∈ range g, (q^g-q^j) := by
  have he (j : ℕ) : ((q⁻¹)^g-(q⁻¹)^j)*(q^g*q^j) = (-1:ℝ)*(q^g-q^j) := by
    rw [inv_pow,inv_pow]
    have := hq.ne
    field_simp
    ring
  have ht := prod_congr (s₁ := range g) rfl (fun j _ => he j)
  simp only [prod_mul_distrib,prod_const,card_range] at ht
  rw [prod_pow_eq_pow_sum,sum_range_id,← Nat.choose_two_right] at ht
  exact ht

theorem reverse_mu (hq : validQ q) (x : Sample s) :
    μ s q⁻¹ (reverseSample q x) = μ s q x * reverseFactor s q := by
  have hn := factors_ne hq s.g
  have hm := factors_ne hq.inv s.g
  have he := inv_factors hq s.g
  have hp : sign s.g ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht := pow_ne_zero s.dG (pow_ne_zero s.g hq.ne)
  simp only [μ,reverseSample,reverseFactor]
  rw [div_eq_iff hm,div_eq_iff ht,div_mul_div_comm,div_mul_eq_mul_div,div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hn (mul_ne_zero hp ht))]
  linear_combination -(x.β*(q^s.g)^s.dG)*he

theorem reverseFactor_limit {v : ℕ → ℝ} (ht : Tendsto v atTop (𝓝 (-1))) (s : Lists) :
    Tendsto (fun i => reverseFactor s (v i)) atTop (𝓝 (reverseFactor s (-1))) :=
  (((ht.pow s.g).pow s.g).mul (ht.pow (s.g.choose 2))).div
    (((ht.pow s.g).pow s.dG).const_mul _) (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (pow_ne_zero _ (by norm_num))))

end Centered
end CriticalFeedback.Dilation
