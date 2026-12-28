module

public import Solution.ReverseFraction

/-! # Coefficient identities on both sides of the reversal grade -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {v : Chart} {ρ lam : ℝ} {y χ : Weights a}

theorem embed_splitTerm (k : ℕ) (x c : ℝ) (H : RPoly) :
    tRF^k * (scalar c * (scalar (H.eval x) - (scalar x / tRF)^k * embed H) /
      (tRF - scalar x)) = embed (C c * splitTerm k H x) := by
  have h := congrArg embed (splitTerm_mul k H x)
  rw [map_mul,map_sub,map_sub,map_mul,map_mul,map_pow,← scalar_eq,← scalar_eq,← scalar_eq,
    scalar_pow,← show tRF = embed X from rfl] at h
  rw [map_mul,← scalar_eq,div_pow]
  field_simp [t_sub_ne x,tRF_ne]
  linear_combination -scalar c * h

theorem reversal_iff (hu : v.u.natDegree ≤ e.s₀+K₀ a) :
    v.reversal a e y χ ρ lam ↔
      reflect (e.s₀+K₀ a) (v.scaled a e lam) = X^(K₀ a)*v.π₀ +
        ∑ i, C (χ i)*splitTerm (K₀ a) (v.core.H e a lam) (ρ*y i) := by
  apply Iff.trans _ embed_injective.eq_iff
  rw [Chart.reversal,← mul_right_inj' (pow_ne_zero (K₀ a) tRF_ne),mul_add,mul_sum]
  simp only [embed_splitTerm,Chart.scaled,reflect_C_mul,map_add,map_sum,map_mul,map_pow embed,
    ← scalar_eq,reciprocal_eq,← inverse_reflect hu,pow_add]
  change _ = tRF^(K₀ a) * embed v.π₀ + _ ↔ _ = tRF^(K₀ a) * embed v.π₀ + _
  rw [show tRF^(K₀ a) * (scalar (lam^(e.M a)) * (tRF^e.s₀ * Bridge.inverseVar (embed v.u))) =
    scalar (lam^(e.M a)) * ((tRF^e.s₀ * tRF^(K₀ a)) * Bridge.inverseVar (embed v.u)) by ring]

theorem high_law (hu : v.u.natDegree ≤ e.s₀+K₀ a) (h : v.reversal a e y χ ρ lam) :
    v.HighLaw a e y χ ρ lam := by
  refine ⟨hu,fun i hi hk => ?_⟩
  have he := congrArg (fun p : RPoly => p.coeff (K₀ a-i)) ((reversal_iff hu).mp h)
  simp only [coeff_reflect,revAt_le (show K₀ a-i ≤ e.s₀+K₀ a by omega),
    show e.s₀+K₀ a-(K₀ a-i) = e.s₀+i by omega,coeff_add,coeff_X_pow_mul',
    ite_eq_right (show ¬K₀ a ≤ K₀ a-i by omega),zero_add,finsetSum_coeff,coeff_C_mul,
    splitTerm_high _ _ hi hk,← mul_assoc] at he
  exact he

theorem low_law (h : v.ok a e y χ ρ lam) {j : ℕ} (hj : j ≤ e.s₀) :
    (v.scaled a e lam).coeff j - (reflect e.s₀ v.π₀).coeff j =
      ∑ i, χ i * ((ρ*y i)^(K₀ a) *
        (divided (v.core.H e a lam) (ρ*y i)).coeff (K₀ a+(e.s₀-j))) := by
  have he := congrArg (fun p : RPoly => p.coeff (K₀ a+(e.s₀-j)))
    ((reversal_iff h.2.2.2.2.2.1).mp h.2.2.2.2.1)
  simp only [coeff_reflect,revAt_le (show K₀ a+(e.s₀-j) ≤ e.s₀+K₀ a by omega),
    show e.s₀+K₀ a-(K₀ a+(e.s₀-j)) = j by omega,coeff_add,coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,finsetSum_coeff,coeff_C_mul,
    splitTerm_low] at he
  rw [he,coeff_reflect,revAt_le hj,add_sub_cancel_left]

theorem reversed_big (hu : v.u.natDegree ≤ e.s₀+K₀ a) (h : v.reversal a e y χ ρ lam) :
    reflect (e.s₀+K₀ a) (v.scaled a e lam) = X^(K₀ a)*v.bigPi a e y χ ρ lam +
      (∑ i, C (χ i) * geomPoly (K₀ a) (ρ*y i)) * v.core.H e a lam := by
  rw [(reversal_iff hu).mp h,Chart.bigPi,mul_add,mul_sum,sum_mul,add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [splitTerm_alt];ring

end CriticalFeedback.Reflection
