module

public import Solution.MomentSpace
public import Solution.FiniteChart

/-! # Divided differences in the reversed chart -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {F : Type} [Field F] {i k : ℕ}

@[expose] def geomPoly (k : ℕ) (x : F) : Polynomial F :=
  ∑ i ∈ range k, C (x^(k-1-i)) * X^i

theorem geomPoly_mul (k : ℕ) (x : F) :
    geomPoly k x * (X-C x) = X^k - C (x^k) := by
  simpa only [geomPoly,map_pow,mul_comm (C x ^ _)] using geom_sum₂_mul X (C x) k

theorem geomPoly_coeff (k : ℕ) (x : F) (i : ℕ) :
    (geomPoly k x).coeff i = if i < k then x^(k-1-i) else 0 := by
  simp only [geomPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  simp

theorem geomPoly_degree (k : ℕ) (x : F) : (geomPoly k x).natDegree ≤ k-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [geomPoly_coeff,ite_eq_right (by omega)]

theorem divided_mul (H : Polynomial F) (x : F) :
    (X-C x) * divided H x = C (H.eval x) - H :=
  mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot])

theorem divided_degree (H : Polynomial F) (x : F) :
    (divided H x).natDegree ≤ H.natDegree-1 := by
  rw [divided,natDegree_divByMonic _ (monic_X_sub_C x),natDegree_X_sub_C]
  apply Nat.sub_le_sub_right
  exact (natDegree_sub_le _ _).trans (by simp)

theorem divided_constant (H : Polynomial F) (x : F) :
    H.coeff 0 = H.eval x + x * (divided H x).coeff 0 := by
  have h := congrArg (fun p : Polynomial F => p.coeff 0) (divided_mul H x)
  simp only [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff_C_zero] at h
  linear_combination h

theorem divided_next (H : Polynomial F) (x : F) (k : ℕ) :
    H.coeff (k+1) = x * (divided H x).coeff (k+1) - (divided H x).coeff k := by
  have h := congrArg (fun p : Polynomial F => p.coeff (k+1)) (divided_mul H x)
  simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_C_succ] at h
  linear_combination h

theorem divided_trunc (H : RPoly) (x : ℝ) (k : ℕ) :
    (truncation k H).eval x = H.eval x + x^(k+1) * (divided H x).coeff k := by
  induction k with
  | zero => simpa [truncation] using divided_constant H x
  | succ k ih =>
    rw [truncation,sum_range_succ,eval_add,eval_monomial,← truncation,ih,divided_next H x,
      pow_succ x (k+1)]
    ring

@[expose] def splitTerm (k : ℕ) (H : Polynomial F) (x : F) :=
  C (x^k) * divided H x + C (H.eval x) * geomPoly k x

theorem splitTerm_mul (k : ℕ) (H : Polynomial F) (x : F) :
    (X-C x) * splitTerm k H x = X^k * C (H.eval x) - C (x^k)*H := by
  rw [splitTerm,mul_add,mul_left_comm,divided_mul,mul_left_comm (X-C x),
    mul_comm (X-C x),geomPoly_mul]
  ring

theorem splitTerm_alt (k : ℕ) (H : Polynomial F) (x : F) :
    splitTerm k H x = X^k * divided H x + geomPoly k x * H := by
  apply mul_left_cancel₀ (monic_X_sub_C x).ne_zero
  rw [splitTerm_mul,mul_add,mul_left_comm,divided_mul,← mul_assoc (X-C x),
    mul_comm (X-C x),geomPoly_mul]
  ring

theorem splitTerm_high (H : RPoly) (x : ℝ) (hi : 1 ≤ i) (hk : i ≤ k) :
    (splitTerm k H x).coeff (k-i) = x^(i-1) * (truncation (k-i) H).eval x := by
  rw [splitTerm,coeff_add,coeff_C_mul,coeff_C_mul,geomPoly_coeff,ite_eq_left (by omega),
    show k-1-(k-i) = i-1 by omega,divided_trunc,mul_add,← mul_assoc,← pow_add,
    show i-1+(k-i+1)=k by omega]
  ring

theorem splitTerm_low (H : RPoly) (x : ℝ) (k i : ℕ) :
    (splitTerm k H x).coeff (k+i) = x^k * (divided H x).coeff (k+i) := by
  rw [splitTerm,coeff_add,coeff_C_mul,coeff_C_mul,geomPoly_coeff,ite_eq_right (by omega),
    mul_zero,add_zero]

end CriticalFeedback.Reflection
