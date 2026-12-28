module

public import Solution.MoveGrades

/-! # Lagrange weights and orthogonal Vandermonde blocks -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {D k : ℕ} {q : ℝ}

theorem lagrange_eq (i : Fin (D+1)) (q : ℝ) :
    lagrange D q i = (∏ j ∈ univ.erase i, (q^i.val-q^j.val))⁻¹ := by
  unfold lagrange
  rw [← prod_erase univ (f := fun j => if j = i then (1:ℝ) else q^i.val-q^j.val)
    (a := i) (by simp)]
  exact congrArg Inv.inv (prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1)

theorem lagrange_ne (hq : validQ q) (i : Fin (D+1)) : lagrange D q i ≠ 0 := by
  rw [lagrange_eq]
  exact inv_ne_zero (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun e =>
    (mem_erase.mp hj).1 (Fin.ext (hq.powers e)).symm)

theorem lagrange_sum (hq : validQ q) {r : ℕ} (hr : r < D) :
    ∑ i : Fin (D+1), lagrange D q i * q^(r*i.val) = 0 := by
  have hu : Function.Injective (fun i : Fin (D+1) => q^i.val) :=
    fun _ _ h => Fin.ext (hq.powers h)
  have hd : (X^r : RPoly).degree < ((univ : Finset (Fin (D+1))).card : WithBot ℕ) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast show r < D+1 by omega
  have he := Lagrange.coeff_eq_sum hu.injOn hd
  rw [card_univ,Fintype.card_fin,Nat.add_sub_cancel,coeff_eq_zero_of_natDegree_lt
    ((natDegree_X_pow _).trans_lt hr)] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun i _ => ?_
  rw [lagrange_eq,eval_X_pow,← pow_mul,Nat.mul_comm r,div_eq_mul_inv,mul_comm]

@[expose] def powers (D k : ℕ) (q : ℝ) : Mat ℝ (D+1) k :=
  Matrix.of fun i j => q^(j.val*i.val)

@[expose] def dualPowers (D k : ℕ) (q : ℝ) : Mat ℝ (D+1) (D+1-k) :=
  diagonal (lagrange D q) * powers D (D+1-k) q

theorem powers_frame (hk : k ≤ D+1) (hq : validQ q) : Frame (powers D k q) := by
  apply frame_of_submatrix (r := Fin.castLE hk)
  have he : (powers D k q).submatrix (Fin.castLE hk) id =
      vandermonde (fun i : Fin k => q^i.val) := by
    ext i j
    simp [powers,vandermonde_apply,← pow_mul,mul_comm]
  rw [he]
  exact det_vandermonde_ne_zero_iff.mpr fun i j h => Fin.ext (hq.powers h)

theorem dual_frame (D k : ℕ) (hq : validQ q) : Frame (dualPowers D k q) :=
  frame_mul_left (by rw [det_diagonal];exact prod_ne_zero_iff.mpr fun i _ => lagrange_ne hq i)
    (powers_frame (Nat.sub_le _ _) hq)

theorem powers_dual (D k : ℕ) (hq : validQ q) :
    (powers D k q)ᵀ * dualPowers D k q = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Eq.trans ?_ (lagrange_sum hq (by omega : i.val+j.val < D))
  refine sum_congr rfl fun r _ => ?_
  rw [dualPowers,diagonal_mul,transpose_apply,powers,powers,of_apply,of_apply,add_mul,pow_add,
    mul_left_comm]

end CriticalFeedback.Dilation.Move
