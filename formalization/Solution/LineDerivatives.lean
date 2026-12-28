module

public import Solution.CorrectedFactor

/-! # What the multiplicity of the two limiting lines forces on each parity row -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem applyV_sqV (U G : Vec n) :
    applyV U (sqV G) = sqSub (applyV (part 0 U) G) + X*sqSub (applyV (part 1 U) G) := by
  rw [applyV,applyV,applyV,sqSub_sum,sqSub_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change U i * sqSub (G i) = sqSub (evenPart (U i)*G i)+X*sqSub (oddPart (U i)*G i)
  rw [sqSub_mul,sqSub_mul,← mul_assoc,← add_mul,← parts_eq]

namespace Centered
variable {k π : ℕ} {U G : Vec n}

theorem contract_phi (hπ : π ≤ 1) (U G : Vec n) :
    contract 2 (X^π * phi2 U G) = X^π * phi2 U (part π G) := by
  ext j
  rw [coeff_contract (by decide : 2 ≠ 0)]
  interval_cases π
  · rw [pow_zero,one_mul,one_mul,phi_coeff,phi_coeff]
    have he : vCoeff (part 0 G) j = vCoeff G (j*2) := by
      funext i
      simp [vCoeff,part,parity,mul_comm]
    rw [he]
  rw [pow_one]
  cases j with
  | zero => simp
  | succ j =>
    rw [show (j+1)*2 = 2*j+1+1 by omega,coeff_X_mul,coeff_X_mul,phi_coeff,phi_coeff]
    have he : vCoeff (part 1 G) j = vCoeff G (2*j+1) := by
      funext i
      simp [vCoeff,part,parity]
    rw [he]

theorem remove_X {A : Polynomial RPoly} {π : ℕ}
    (he : (X-C (X^2) : Polynomial RPoly)^k ∣ X^π*A) :
    (X-C (X^2) : Polynomial RPoly)^k ∣ A := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    have h₁ : X-C (X^2) ∣ X^π*A := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans he
    have hz := dvd_iff_isRoot.mp h₁
    rw [IsRoot,eval_mul,eval_X_pow] at hz
    obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show IsRoot A (X^2) from
      (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)))
    rw [pow_succ',hB,mul_left_comm] at he
    rw [pow_succ',hB]
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (X_sub_C_ne_zero _)).mp he))

theorem parity_dvd (hπ : π ≤ 1) (h : (X^2-C (X^2) : Polynomial RPoly)^k ∣ phi2 U G) :
    (X-C (X^2) : Polynomial RPoly)^k ∣ phi2 U (part π G) := by
  have he : (expand RPoly 2) ((X-C (X^2))^k) ∣ X^π*phi2 U G := by
    rw [map_pow,map_sub,expand_X,expand_C]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨B,hB⟩ := he
  apply remove_X (π := π)
  rw [← contract_phi hπ,hB,mul_comm _ B,contract_mul_expand (by decide : 2 ≠ 0)]
  exact dvd_mul_left _ _

theorem derivative_phi (U G : Vec n) (j : ℕ) :
    (⇑derivative)^[j] (phi2 U G) = phi2 U (deriv G j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,deriv_succ]
    simp only [phi2,derivative_sum,derivative_C_mul,derivative_map]
    rfl

theorem line_kills (h : (X-C (X^2) : Polynomial RPoly)^k ∣ phi2 U G) :
    kills (part 0 U) (part 1 U) G k := by
  intro j hj
  have he := pow_sub_dvd_iterate_derivative_of_pow_dvd j h
  have hz := dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : k-j ≠ 0)).trans he)
  rw [IsRoot,derivative_phi,phi_eval] at hz
  change applyV U (sqV (deriv G j)) = 0 at hz
  rw [applyV_sqV] at hz
  exact ⟨by simpa using congrArg evenPart hz,by simpa using congrArg oddPart hz⟩

end Centered
end CriticalFeedback.Dilation
