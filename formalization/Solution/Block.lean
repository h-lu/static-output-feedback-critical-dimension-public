module

public import Solution.Minors

/-!
# Coordinate block identities

The block operations in the statement have flattened finite ordinal
indices. We transfer multiplication to sum indices and back. The final
identity is a Schur determinant formula with all denominators cleared.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {R T : Type} {m n p q r s : ℕ}

theorem map_stack (A : Mat R m p) (B : Mat R n p) (f : R → T) :
    (stack A B).map f = stack (A.map f) (B.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [stack]

theorem map_beside (A : Mat R m n) (B : Mat R m p) (f : R → T) :
    (beside A B).map f = beside (A.map f) (B.map f) := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp [beside]

theorem transpose_stack (A : Mat R m p) (B : Mat R n p) :
    (stack A B)ᵀ = beside Aᵀ Bᵀ := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp [beside, stack]

theorem transpose_beside (A : Mat R m n) (B : Mat R m p) :
    (beside A B)ᵀ = stack Aᵀ Bᵀ := by
  rw [← transpose_transpose A, ← transpose_transpose B, ← transpose_stack, transpose_transpose]
  simp

@[simp] theorem beside_left (A : Mat R m n) (B : Mat R m p) (i : Fin m) (j : Fin n) :
    beside A B i (Fin.castAdd p j) = A i j := by simp [beside]

@[simp] theorem beside_right (A : Mat R m n) (B : Mat R m p) (i : Fin m) (j : Fin p) :
    beside A B i (Fin.natAdd n j) = B i j := by simp [beside]

@[simp] theorem stack_top (A : Mat R m p) (B : Mat R n p) (i : Fin m) (j : Fin p) :
    stack A B (Fin.castAdd n i) j = A i j := by simp [stack]

@[simp] theorem stack_bottom (A : Mat R m p) (B : Mat R n p) (i : Fin n) (j : Fin p) :
    stack A B (Fin.natAdd m i) j = B i j := by simp [stack]

section Semiring
variable [Semiring R]

theorem stack_mul (A : Mat R m p) (B : Mat R n p) (D : Mat R p q) :
    stack A B * D = stack (A * D) (B * D) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [Matrix.mul_apply, stack]

theorem mul_beside (A : Mat R m n) (B : Mat R n p) (D : Mat R n q) :
    A * beside B D = beside (A * B) (A * D) := by
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp [Matrix.mul_apply, beside]

theorem beside_mul_stack (A : Mat R r m) (B : Mat R r n) (H : Mat R m s) (J : Mat R n s) :
    beside A B * stack H J = A * H + B * J := by
  unfold beside stack
  rw [← submatrix_mul _ _ _ _ _ finSumFinEquiv.symm.bijective, submatrix_id_id,
    fromCols_mul_fromRows]

theorem beside_mul_basis (A : Mat R r m) (B : Mat R r p) (Y : BasisMat R m p) :
    beside A B * Y = A * upper Y + B * lower Y := by
  calc
    _ = beside A B * stack (upper Y) (lower Y) := by rw [stack_upper_lower]
    _ = _ := beside_mul_stack _ _ _ _

theorem stack_one : stack (beside (1 : Mat R m m) (0 : Mat R m p))
    (beside (0 : Mat R p m) (1 : Mat R p p)) = 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
  cases i <;> cases j <;> simp [stack, beside, Matrix.one_apply]

end Semiring

theorem block_schur [CommRing R] (A : Mat R n n) (B : Mat R n m)
    (E : Mat R m n) (D : Mat R m m) :
    A.det^m * (fromBlocks A B E D).det =
      A.det * (A.det • D - E * A.adjugate * B).det := by
  let L := fromBlocks (1 : Mat R n n) 0 (-(E * A.adjugate)) (A.det • (1 : Mat R m m))
  have hl : L.det = A.det^m := by simp [L, det_fromBlocks_zero₁₂]
  have he : L * fromBlocks A B E D =
      fromBlocks A B 0 (A.det • D - E * A.adjugate * B) := by
    simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.neg_mul, Matrix.smul_mul]
    rw [Matrix.mul_assoc E _ A, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, neg_add_cancel,
      neg_add_eq_sub]
  rw [← hl, ← Matrix.det_mul, he, det_fromBlocks_zero₂₁]

section Field
variable [Field R]

@[expose] def transferRows (S : PlantOver R m p) : Mat (Polynomial R) m (m+p) :=
  beside (S.1.charpoly • (1 : Mat (Polynomial R) m m))
    (- (S.2.2.map C * S.1.charmatrix.adjugate * S.2.1.map C))

theorem extended_scaled (S : PlantOver R m p) (Y : BasisMat R m p) :
    S.1.charpoly^m * extended S Y = S.1.charpoly * planeDet (transferRows S) Y := by
  unfold extended planeDet transferRows
  rw [charpoly, block_schur, Matrix.map_neg _ (map_neg C), Matrix.map_neg _ (map_neg C),
    Matrix.map_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h : upper (Y.map C) = (upper Y).map C := rfl
  have h' : lower (Y.map C) = (lower Y).map C := rfl
  rw [beside_mul_basis, h, h', Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul,
    Matrix.mul_assoc (_ * _) _ ((lower Y).map C), sub_eq_add_neg]

end Field
end CriticalFeedback
