module

public import Solution.FactorialDet
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The rectangular hook product and exact division

The change from powers to monic falling factorials is unit triangular.
For consecutive integer nodes we translate back to consecutive nodes
beginning at zero. The resulting triangular determinant computes the
Vandermonde product without a division in the natural numbers.
-/

public section
noncomputable section
open Matrix Polynomial Finset
open scoped Classical

namespace CriticalFeedback.Degree
variable {m N p : ℕ}

@[expose] def topPivot (m p : ℕ) : Pivot m (m+p) :=
  ⟨fun i => ⟨p + i.val, by omega⟩, fun _ _ h => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h _)⟩

theorem topPivot_val (m p : ℕ) (i : Fin m) : ((topPivot m p).val i).val = p + i.val := rfl

theorem below_top (I : Pivot m (m+p)) : Below I (topPivot m p) := by
  intro i
  have := pivot_upper I i
  change (I.val i).val ≤ p + i.val
  omega

theorem weight_top (m p : ℕ) : weight (topPivot m p) = m*p := by
  simp [weight, topPivot_val]

theorem falling_det (F : Type) [Field F] (v : Fin m → ℕ) :
    (Matrix.of fun i j : Fin m => ((v i).descFactorial j.val : F)).det =
      (vandermonde fun i => (v i : F)).det := by
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j => descPochhammer F j.val)
    (fun _ => descPochhammer_natDegree _ _) (fun _ => monic_descPochhammer _ _)]
  simp only [descPochhammer_eval_eq_descFactorial]

theorem falling_triangular (m : ℕ) :
    (vandermonde (fun i : Fin m => (i.val : ℚ))).det =
      ∏ i : Fin m, (i.val.factorial : ℚ) := by
  rw [← falling_det ℚ Fin.val]
  let A : Mat ℚ m m := Matrix.of fun i j => (i.val.descFactorial j.val : ℚ)
  have ht : A.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [A, Nat.descFactorial_eq_zero_iff_lt.mpr hij]
  rw [det_of_isLowerTriangular _ ht]
  simp [A, Nat.descFactorial_self]

theorem scale_factorial_entry (i j : ℕ) :
    (i.factorial : ℚ) * factorialEntry i j = i.descFactorial j := by
  by_cases h : j ≤ i
  · have ht := congrArg (fun a : ℕ => (a : ℚ)) (Nat.factorial_mul_descFactorial h)
    rw [Nat.cast_mul] at ht
    rw [factorialEntry, ite_eq_left h, ← mul_div_assoc, mul_one, div_eq_iff (by positivity),
      mul_comm, ht]
  · simp [factorialEntry, h, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]

theorem factorial_vandermonde (I : Pivot m N) :
    (∏ i, ((I.val i).val.factorial : ℚ)) * (factorialMatrix I).det =
      (vandermonde fun i => ((I.val i).val : ℚ)).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_mul, ← falling_det ℚ (fun i => (I.val i).val)]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.diagonal_mul]
  exact scale_factorial_entry _ _

theorem top_factorial (m p : ℕ) :
    (∏ i : Fin m, ((p+i.val).factorial : ℚ)) * (factorialMatrix (topPivot m p)).det =
      ∏ i : Fin m, (i.val.factorial : ℚ) := by
  have he := factorial_vandermonde (topPivot m p)
  simp only [topPivot_val, Nat.cast_add, add_comm (p : ℚ), det_vandermonde_add,
    falling_triangular] at he
  exact he

theorem chains_product (m p : ℕ) :
    chains (topPivot m p) * (∏ i ∈ range m, (p+i).factorial) =
      (m*p).factorial * ∏ i ∈ range m, i.factorial := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => (p+i).factorial),
    ← Fin.prod_univ_eq_prod_range Nat.factorial]
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [chains_factorial, weight_top, mul_assoc, mul_comm (factorialMatrix _).det,
    top_factorial]

theorem factorial_prod_pos (m p : ℕ) : 0 < ∏ i ∈ range m, (p+i).factorial :=
  prod_pos fun _ _ => Nat.factorial_pos _

theorem chains_top (m p : ℕ) : chains (topPivot m p) = count m p := by
  unfold count
  rw [← chains_product, Nat.mul_div_cancel _ (factorial_prod_pos m p)]

theorem count_product (m p : ℕ) :
    count m p * (∏ i ∈ range m, (p+i).factorial) =
      (m*p).factorial * ∏ i ∈ range m, i.factorial := by
  rw [← chains_top, chains_product]

theorem hook_factorial (m p : ℕ) :
    (∏ i ∈ range m, i.factorial) * hookProduct m p =
      ∏ i ∈ range m, (p+i).factorial := by
  rw [hookProduct, ← Fin.prod_univ_eq_prod_range Nat.factorial,
    ← Fin.prod_univ_eq_prod_range (fun i => (p+i).factorial),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := Nat.factorial_mul_ascFactorial i.val p
  rw [Nat.ascFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range,
    Nat.add_comm i.val p] at he
  simp_rw [show ∀ j : Fin p, i.val+j.val+1 = i.val+1+j.val from fun j => by omega]
  exact he

theorem hook_identity (m p : ℕ) : count m p * hookProduct m p = (m*p).factorial := by
  have h : 0 < ∏ i ∈ range m, i.factorial := prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right h
  rw [mul_assoc, mul_comm (hookProduct m p), hook_factorial, count_product]

theorem hook_symmetric (m p : ℕ) : hookProduct m p = hookProduct p m := by
  rw [hookProduct, hookProduct, Finset.prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by omega

theorem hook_pos (m p : ℕ) : 0 < hookProduct m p :=
  prod_pos fun _ _ => prod_pos fun _ _ => Nat.succ_pos _

theorem count_pos (m p : ℕ) : 0 < count m p := by
  have h := Nat.factorial_pos (m*p)
  rw [← hook_identity] at h
  exact Nat.pos_of_ne_zero (left_ne_zero_of_mul h.ne')

theorem count_symmetric (m p : ℕ) : count m p = count p m := by
  apply Nat.eq_of_mul_eq_mul_right (hook_pos m p)
  rw [hook_identity, hook_symmetric, hook_identity, Nat.mul_comm m p]

theorem productFormula : ProductFormula := by
  intro m p _ _
  exact ⟨count_pos m p, count_symmetric m p, count_product m p, hook_identity m p,
    topPivot m p, topPivot_val m p, weight_top m p, chains_top m p⟩

end CriticalFeedback.Degree
