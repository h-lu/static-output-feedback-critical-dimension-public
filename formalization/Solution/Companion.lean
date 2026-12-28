module

public import Solution.Block

/-!
# Companion blocks in the specified flattened order

The state indices come in p blocks of size m. The weight matrix Q sums
their rows with descending powers of X. Its product with the characteristic
matrix of the pure shift has only the first block column nonzero.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Companion
variable {F : Type} [Field F] {m p r : ℕ}

@[expose] def pos (m p : ℕ) : Fin (m*p) ≃ Fin p × Fin m :=
  (finCongr (Nat.mul_comm m p)).trans finProdFinEquiv.symm

theorem pos_eq (i : Fin (m*p)) : pos m p i = blockPos m p i := rfl

theorem pos_val (i : Fin (m*p)) :
    i.val = (pos m p i).2.val + m * (pos m p i).1.val := by
  rw [← finProdFinEquiv_apply_val, pos, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

@[expose] def shift (F : Type) [Field F] (m p : ℕ) : Mat F (m*p) (m*p) :=
  Matrix.of fun i j => if (pos m p i).1.val + 1 = (pos m p j).1.val ∧
    (pos m p i).2 = (pos m p j).2 then 1 else 0

@[expose] def readout (F : Type) [Field F] (m p : ℕ) : Mat F m (m*p) :=
  Matrix.of fun i j => if (pos m p j).1.val = 0 ∧ i = (pos m p j).2 then 1 else 0

@[expose] def weights (F : Type) [Field F] (m p : ℕ) : Mat (Polynomial F) m (m*p) :=
  Matrix.of fun i j => if i = (pos m p j).2 then X ^ (p - 1 - (pos m p j).1.val) else 0

@[expose] def low (p : ℕ) (W : Mat (Polynomial F) m r) : Mat F (m*p) r :=
  Matrix.of fun i j => (W (pos m p i).2 j).coeff (p - 1 - (pos m p i).1.val)

@[expose] def left (W : Mat F r (m+p)) : Mat F r m := W.submatrix id (Fin.castAdd p)
@[expose] def right (W : Mat F r (m+p)) : Mat F r p := W.submatrix id (Fin.natAdd m)

omit [Field F] in
theorem beside_split (W : Mat F r (m+p)) : beside (left W) (right W) = W := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp [left, right, beside]

theorem shift_zero {i j : Fin (m*p)} (h : j ≤ i) : shift F m p i j = 0 := by
  unfold shift
  rw [of_apply]
  split
  · next he =>
      have hi := pos_val (m := m) (p := p) i
      have hj := pos_val (m := m) (p := p) j
      rw [← he.1, ← he.2, Nat.mul_add, Nat.mul_one] at hj
      have hpos := (pos m p i).2.isLt
      omega
  · rfl

theorem shift_det (F : Type) [Field F] (m p : ℕ) :
    (shift F m p).charmatrix.det = X^(m*p) := by
  have h : (shift F m p).charmatrix.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [charmatrix_apply_ne _ _ _ hji.ne', shift_zero hji.le, C_0, neg_zero]
  rw [det_of_isUpperTriangular h]
  simp [charmatrix_apply_eq, shift_zero le_rfl]

theorem weights_mul (A : Mat (Polynomial F) (m*p) r) (i : Fin m) (j : Fin r) :
    (weights F m p * A) i j =
      ∑ k : Fin p, X^(p - 1 - k.val) * A ((pos m p).symm (k,i)) j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (pos m p).symm, Fintype.sum_prod_type]
  simp [weights, ite_mul]

theorem weights_shift (i : Fin m) (j : Fin (m*p)) :
    (weights F m p * (shift F m p).map C) i j =
      if (pos m p j).1.val ≠ 0 ∧ i = (pos m p j).2 then
        X^(p - (pos m p j).1.val) else 0 := by
  rw [weights_mul]
  let a := (pos m p j).1
  let b := (pos m p j).2
  change _ = if a.val ≠ 0 ∧ i = b then X^(p-a.val) else 0
  by_cases h : a.val ≠ 0 ∧ i = b
  · let k : Fin p := ⟨a.val-1, by omega⟩
    rw [Finset.sum_eq_single k, ite_eq_left h]
    · have hk : k.val + 1 = a.val := Nat.sub_add_cancel (by omega)
      have ht : p - 1 - k.val = p - a.val := by omega
      simp [shift, ← show a = (pos m p j).1 from rfl, ← show b = (pos m p j).2 from rfl,
        h.2, hk, ht]
    · intro l _ hl
      have hn : l.val + 1 ≠ (pos m p j).1.val := by
        change l.val + 1 ≠ a.val
        intro h'
        exact hl (Fin.ext (show l.val = a.val-1 by omega))
      simp [shift, hn]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hn : ¬ (l.val + 1 = (pos m p j).1.val ∧ i = (pos m p j).2) :=
      fun hh => h ⟨by change (pos m p j).1.val ≠ 0; omega, hh.2⟩
    simp [shift, hn]

theorem weights_charmatrix (F : Type) [Field F] (m p : ℕ) :
    weights F m p * (shift F m p).charmatrix =
      (X^p : Polynomial F) • (readout F m p).map C := by
  rw [charmatrix, scalar_apply, ← smul_one_eq_diagonal]
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, weights_shift]
  simp only [weights, readout,
    of_apply, Matrix.map_apply]
  have he : (p-1-(pos m p j).1.val) + 1 = p - (pos m p j).1.val := by
    have := (pos m p j).1.isLt
    omega
  by_cases hb : i = (pos m p j).2 <;> by_cases ha : (pos m p j).1.val = 0 <;>
    simp [hb, ← pow_succ', he, ha]
  rw [Nat.sub_add_cancel (show 1 ≤ p from Nat.zero_lt_of_lt (pos m p j).1.isLt)]

theorem weights_low (W : Mat (Polynomial F) m r) (hw : entriesLE p W) :
    weights F m p * (low p W).map C + (X^p : Polynomial F) • (coefficient W p).map C = W := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, weights_mul, Matrix.smul_apply, smul_eq_mul]
  have ht : ∀ k : Fin p, p - 1 - k.val = (Fin.revPerm k).val :=
    fun k => by change _ = k.rev.val; rw [Fin.val_rev]; omega
  have hs := (W i j).as_sum_range_C_mul_X_pow' (show (W i j).natDegree < p+1 by
    exact Nat.lt_succ_of_le (hw i j))
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm] at hs
  simp only [low, coefficient, Matrix.map_apply, Matrix.of_apply, Equiv.apply_symm_apply]
  refine Eq.trans ?_ hs.symm
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht k, mul_comm]
  · rw [mul_comm]

@[expose] def plant (W : Mat (Polynomial F) m (m+p)) : PlantOver F m p :=
  (shift F m p - left (low p W) * readout F m p, -right (low p W), readout F m p)

theorem realization_eq (W : Mat RPoly m (m+p)) : realization W = plant W := by
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  change _ = shift ℝ m p - left (low p W) * readout ℝ m p
  ext i j
  by_cases h : (blockPos m p j).1.val = 0
  · simp [realization, shift, left, low, readout, Matrix.mul_apply, pos_eq, h,
      mul_ite]
  · simp [realization, shift, left, low, readout, Matrix.mul_apply, pos_eq, h]
    rfl


/-- Cancel the first block column of the companion perturbation with the
bottom rows. The second block of columns now uses every low coefficient. -/
theorem eliminate_low (W : Mat (Polynomial F) m (m+p)) (Y : BasisMat F m p) :
    extended (plant W) Y =
      (fromBlocks (shift F m p).charmatrix ((low p W * Y).map C)
        (-(readout F m p).map C) ((upper Y).map C)).det := by
  let L := fromBlocks (1 : Mat (Polynomial F) (m*p) (m*p)) ((left (low p W)).map C)
    0 (1 : Mat (Polynomial F) m m)
  have hl : L.det = 1 := by simp [L]
  have ha : (plant W).1.charmatrix =
      (shift F m p).charmatrix + (left (low p W)).map C * (readout F m p).map C := by
    simp only [plant, charmatrix, RingHom.mapMatrix_apply, Matrix.map_sub _ (_root_.map_sub C),
      Matrix.map_mul, sub_sub_eq_add_sub]
    abel
  have hb : low p W * Y =
      left (low p W) * upper Y + right (low p W) * lower Y := by
    rw [← beside_mul_basis, beside_split]
  have hc : (-(plant W).2.2).map C = -(readout F m p).map C :=
    Matrix.map_neg C (_root_.map_neg C) (readout F m p)
  have hj : -((plant W).2.1 * lower Y) = right (low p W) * lower Y := by
    rw [show (plant W).2.1 = -right (low p W) from rfl, Matrix.neg_mul, neg_neg]
  rw [extended, ← one_mul (Matrix.det _), ← hl, ← Matrix.det_mul, ha, hb, hc, hj]
  simp only [L, fromBlocks_multiply,
    Matrix.map_add _ (_root_.map_add C),
    Matrix.map_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_neg, add_neg_cancel_right,
    zero_add, add_comm]

/-- Multiply by the weighted block row. No inverse of a frame minor occurs. -/
theorem eliminate_shift (J : Mat (Polynomial F) (m*p) m) (H : Mat (Polynomial F) m m) :
    (fromBlocks (shift F m p).charmatrix J (-(readout F m p).map C) H).det =
      (weights F m p * J + (X^p : Polynomial F) • H).det := by
  let L := fromBlocks (1 : Mat (Polynomial F) (m*p) (m*p)) 0 (weights F m p)
    ((X^p : Polynomial F) • (1 : Mat (Polynomial F) m m))
  have hl : L.det = (shift F m p).charmatrix.det := by
    simp [L, det_fromBlocks_zero₁₂, shift_det, ← pow_mul, Nat.mul_comm]
  apply mul_left_cancel₀ (show (shift F m p).charmatrix.det ≠ 0 by rw [shift_det]; exact pow_ne_zero _ X_ne_zero)
  conv_lhs => lhs; rw [← hl]
  rw [← Matrix.det_mul]
  simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
    weights_charmatrix, Matrix.smul_mul, smul_neg, add_neg_cancel, det_fromBlocks_zero₂₁]

theorem companion_realization (W : Mat (Polynomial F) m (m+p))
    (hw : entriesLE p W) (hc : coefficient W p = beside (1 : Mat F m m) (0 : Mat F m p))
    (Y : BasisMat F m p) : extended (plant W) Y = planeDet W Y := by
  rw [eliminate_low, eliminate_shift, planeDet]
  have he : (coefficient W p).map C * Y.map C = (upper Y).map C := by
    rw [← Matrix.map_mul, hc, beside_mul_basis, Matrix.one_mul, Matrix.zero_mul, add_zero]
  apply congrArg Matrix.det
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← he, ← Matrix.smul_mul, ← Matrix.add_mul,
    weights_low W hw]

end CriticalFeedback.Companion

namespace CriticalFeedback

theorem realize : Realize := by
  intro m p _ _ W hw Y _
  rw [Companion.realization_eq]
  exact Companion.companion_realization W hw.1 hw.2 Y

end CriticalFeedback
