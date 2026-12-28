module

public import Solution.ChartErrors

/-! # Uniform estimates for the two groups of coefficients -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}
  {v : Chart} {ρ lam B : ℝ}

@[expose] def Chart.Errors (v : Chart) (a : ℕ) (e : Grades) (M : Moments ℝ a) (ρ lam B : ℝ) :=
  (∀ i : ℕ, 1 ≤ i → i ≤ K₀ a →
    |v.high a e lam i - ρ^(i-1) * applyMom a M (X^(i-1) * dilate ρ (v.core.H e a lam))| ≤
      B*ρ^(K₀ a)) ∧
  coeffNorm (truncation e.s₀ (v.scaled a e lam) - reflect e.s₀ v.π₀) ≤ B*ρ^(K₀ a)

theorem uniform_errors (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ lam : ℝ, 0 < ρ → ρ < 1 → |lam+1| ≤ 1/2 →
      ∀ v : Chart, v.ok a e y χ ρ lam → v.Errors a e M ρ lam B := by
  obtain ⟨B,hB,h⟩ := uniform_dividedSum ha e y (fun i => χ i*y i^K₀ a)
  refine ⟨max B (Real.sqrt (e.s₀+1:ℝ)*B),hB.trans_le (le_max_left _ _),?_⟩
  intro ρ lam hp hρ hl v hv
  have hx : coeffNorm (chartErr a y χ ρ (v.core.H e a lam)) ≤ B :=
    h ρ lam (by rw [abs_of_pos hp];exact hρ.le) hl _ hv.1
  have he (k : ℕ) : |ρ^(K₀ a)*(chartErr a y χ ρ (v.core.H e a lam)).coeff k| ≤ B*ρ^(K₀ a) := by
    rw [abs_mul,abs_of_pos (pow_pos hp _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((coeff_le_norm _ _).trans hx) (pow_nonneg hp.le _)
  constructor
  · intro i hi hk
    rw [high_error ha hg hr hv hi hk]
    exact (he _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp.le _))
  rw [mul_assoc]
  apply norm_of_coeff (by positivity) ((natDegree_sub_le _ _).trans (max_le (trunc_degree e.s₀ _)
    (natDegree_reflect_le.trans (max_le le_rfl hv.2.1))))
  intro j hj
  rw [low_error hv hj]
  exact he _

theorem Chart.Errors.pi_bound (h : v.Errors a e M ρ lam B) (hv : v.π₀.natDegree ≤ e.s₀)
    (hh : B*ρ^(K₀ a) ≤ v.normN a e lam) :
    coeffNorm v.π₀ ≤ (Real.sqrt (e.s₀+1:ℝ)*2) * v.normN a e lam := by
  have ht := h.2.trans hh
  rw [← reflect_norm hv,mul_assoc]
  have hn : 0 ≤ v.normN a e lam := coeffNorm_nonneg _
  apply norm_of_coeff (by positivity) (natDegree_reflect_le.trans (max_le le_rfl hv))
  intro j hj
  have he := (coeff_le_norm _ j).trans ht
  rw [coeff_sub,trunc_coeff,ite_eq_left hj] at he
  have hu : |(v.scaled a e lam).coeff j| ≤ v.normN a e lam := coeff_le_norm _ _
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end CriticalFeedback.Reflection
