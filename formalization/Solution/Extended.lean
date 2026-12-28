module

public import Solution.PolynomialMatrix

/-!
# The block determinant on all frames (2.2)–(2.3)

Only the passage from a frame to a gain needs an invertible upper block.
The degree, leading coefficient, basis-change rule and continuity are valid
on the full matrix space, including the zero matrix.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback

variable {F : Type} {m p : ℕ}

@[simp] theorem upper_stack (H : Mat F m m) (J : Mat F p m) :
    upper (stack H J) = H := by
  ext i j
  simp [upper, stack]

@[simp] theorem lower_stack (H : Mat F m m) (J : Mat F p m) :
    lower (stack H J) = J := by
  ext i j
  simp [lower, stack]

@[simp] theorem upper_graph (K : Gain m p) : upper (graph K) = 1 := upper_stack _ _
@[simp] theorem lower_graph (K : Gain m p) : lower (graph K) = K := lower_stack _ _

theorem blocks_ext {Y Z : BasisMat F m p} (hu : upper Y = upper Z)
    (hl : lower Y = lower Z) : Y = Z := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl k => exact congrArg (fun A => A k j) hu
  | inr k => exact congrArg (fun A => A k j) hl

@[simp] theorem stack_upper_lower (Y : BasisMat F m p) :
    stack (upper Y) (lower Y) = Y := blocks_ext (upper_stack _ _) (lower_stack _ _)

variable [Field F]

@[simp] theorem upper_mul (Y : BasisMat F m p) (D : Mat F m m) :
    upper (Y * D) = upper Y * D := by
  unfold upper
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]

@[simp] theorem lower_mul (Y : BasisMat F m p) (D : Mat F m m) :
    lower (Y * D) = lower Y * D := by
  unfold lower
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]

theorem eq_graph_mul {Y : BasisMat F m p} (h : (upper Y).det ≠ 0) :
    Y = stack (1 : Mat F m m) (lower Y * (upper Y)⁻¹) * upper Y := by
  apply blocks_ext
  · simp
  · simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]

/-- The first state columns have grade one, the last output columns grade zero. -/
theorem extended_degree (S : PlantOver F m p) (Y : BasisMat F m p) :
    (extended S Y).natDegree ≤ m*p ∧ (extended S Y).coeff (m*p) = (upper Y).det := by
  let A := Matrix.fromBlocks S.1.charmatrix ((-(S.2.1 * lower Y)).map C)
    ((-S.2.2).map C) ((upper Y).map C)
  let d : Fin (m*p) ⊕ Fin m → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hsum : ∑ j, d j = m*p := by simp [d, Fintype.sum_sum_type]
  have hd : ∀ i j, (A i j).natDegree ≤ d j := by
    rintro (i|i) (j|j)
    · by_cases hij : i = j
      · subst j
        simp [A, d]
      · simp [A, d, hij]
    all_goals simp [A, d]
  have hlead : (Matrix.of fun i j => (A i j).coeff (d j)) =
      Matrix.fromBlocks (1 : Mat F (m*p) (m*p)) (-(S.2.1 * lower Y)) 0 (upper Y) := by
    ext i j
    cases i <;> cases j
    · simp [A, d, charmatrix_apply, diagonal_apply, Matrix.one_apply]
      split <;> simp
    all_goals simp [A, d]
  have h := graded_det A d hd
  have h' := coeff_graded_det A d hd
  rw [hsum] at h h'
  rw [hlead, det_fromBlocks_zero₂₁, det_one, one_mul] at h'
  exact ⟨h, h'⟩

theorem det_map_ring {R T : Type} [CommRing R] [CommRing T] {ι : Type}
    [Fintype ι] [DecidableEq ι] (f : R →+* T) (A : Matrix ι ι R) :
    (A.map f).det = f A.det :=
  (f.map_det A).symm

theorem extended_mul (S : PlantOver F m p) (Y : BasisMat F m p) (D : Mat F m m) :
    extended S (Y * D) = C D.det * extended S Y := by
  let A := Matrix.fromBlocks S.1.charmatrix ((-(S.2.1 * lower Y)).map C)
    ((-S.2.2).map C) ((upper Y).map C)
  let B := Matrix.fromBlocks (1 : Mat (Polynomial F) (m*p) (m*p)) 0 0 (D.map C)
  have h : extended S (Y * D) = (A * B).det := by
    simp only [A, B, extended, fromBlocks_multiply, upper_mul, lower_mul,
      Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, ← Matrix.map_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
  rw [h, Matrix.det_mul]
  have hB : B.det = C D.det := by
    unfold B
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_map_ring]
  rw [hB, mul_comm]
  rfl

theorem extended_stack (S : PlantOver F m p) (K : Mat F p m) :
    extended S (stack 1 K) = (S.1 + S.2.1 * K * S.2.2).charpoly := by
  unfold extended
  rw [upper_stack, lower_stack, Matrix.map_one _ C_0 C_1, det_fromBlocks_one₂₂,
    ← Matrix.map_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, charpoly, charmatrix, charmatrix,
    map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, sub_add_eq_sub_sub]

theorem extended_affine (S : PlantOver F m p) (Y : BasisMat F m p)
    (h : (upper Y).det ≠ 0) :
    extended S Y = C (upper Y).det *
        (S.1 + S.2.1 * (lower Y * (upper Y)⁻¹) * S.2.2).charpoly := by
  calc
    _ = extended S (stack 1 (lower Y * (upper Y)⁻¹) * upper Y) :=
      congrArg _ (eq_graph_mul h)
    _ = _ := by rw [extended_mul, extended_stack]

theorem extended_graph (S : Plant m p) (K : Gain m p) :
    extended S (graph K) = (closedLoop S K).charpoly := extended_stack S K

theorem continuous_upper : Continuous (fun Y : BasisMat ℝ m p => upper Y) :=
  continuous_id.matrix_submatrix _ _

theorem continuous_lower : Continuous (fun Y : BasisMat ℝ m p => lower Y) :=
  continuous_id.matrix_submatrix _ _

theorem continuous_extended :
    CoeffContinuous (fun x : Plant m p × BasisMat ℝ m p => extended x.1 x.2) := by
  unfold extended
  apply CoeffContinuous.det
  rintro (i|i) (j|j)
  · simp only [fromBlocks_apply₁₁, charmatrix_apply]
    exact (CoeffContinuous.const _).sub
      (CoeffContinuous.of_C (continuous_fst.fst.matrix_elem i j))
  · exact CoeffContinuous.of_C
      ((continuous_fst.snd.fst.matrix_mul
        (continuous_lower.comp continuous_snd)).neg.matrix_elem i j)
  · exact CoeffContinuous.of_C (continuous_fst.snd.snd.neg.matrix_elem i j)
  · exact CoeffContinuous.of_C ((continuous_upper.comp continuous_snd).matrix_elem i j)

theorem extendedIdentities : ExtendedIdentities := by
  intro m p _ _
  refine ⟨?_, extended_graph, continuous_extended⟩
  intro F _ S Y
  exact ⟨(extended_degree S Y).1, (extended_degree S Y).2, extended_mul S Y,
    extended_affine S Y⟩

end CriticalFeedback
