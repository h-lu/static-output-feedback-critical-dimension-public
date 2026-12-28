module

public import Solution.Block

/-!
# Kernels, completions and complementary determinants

A full row rank matrix admits a right inverse. Adjoining a kernel basis
to the columns of the right inverse in either order gives invertible
coordinates. We keep both orders explicit to track the determinant factor
in the complementary construction.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {F : Type} [Field F] {m p N r : ℕ}

theorem exists_frame_le {W : Submodule F (Fin N → F)} (h : m ≤ Module.finrank F W) :
    ∃ Y : Mat F N m, Frame Y ∧ spanCols Y ≤ W := by
  let b := Module.finBasis F W
  let f := Fin.castLE h
  let Y : Mat F N m := .of fun i j => (b (f j)).val i
  have hf : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val (Module.finrank F W)) e)
  exact ⟨Y, frame_iff_independent.mpr
    ((b.linearIndependent.comp f hf).map' W.subtype W.ker_subtype),
    spanCols_le.mpr (fun j => (b (f j)).property)⟩

theorem ker_dim (A : Mat F r N) :
    A.rank + Module.finrank F (LinearMap.ker A.toLin') = N := by
  have he := A.toLin'.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at he
  exact he

theorem spanCols_le_ker {A : Mat F r N} {Y : Mat F N m} :
    spanCols Y ≤ LinearMap.ker A.toLin' ↔ A * Y = 0 := by
  rw [spanCols_le]
  exact ⟨fun h => Matrix.ext (fun i j => congrFun (show A.toLin' (Y.col j) = 0 from h j) i),
    fun h j => show A.toLin' (Y.col j) = 0 from funext (fun i => congrArg (fun T => T i j) h)⟩

theorem frame_of_ker (A : Mat F p N) (h : m + A.rank ≤ N) :
    ∃ Y : Mat F N m, Frame Y ∧ A * Y = 0 := by
  have hdim := ker_dim A
  obtain ⟨Y, hy, he⟩ := exists_frame_le (W := LinearMap.ker A.toLin') (m := m) (by omega)
  exact ⟨Y, hy, spanCols_le_ker.mp he⟩

theorem kernel_basis {A : Mat F p N} (hr : A.rank = p) (hn : N = m + p) :
    ∃ Z : Mat F N m, Frame Z ∧ spanCols Z = LinearMap.ker A.toLin' ∧ A * Z = 0 := by
  obtain ⟨Z, hz, he⟩ := frame_of_ker A (m := m) (by omega)
  refine ⟨Z, hz, Submodule.eq_of_le_of_finrank_le (spanCols_le_ker.mpr he) ?_, he⟩
  rw [finrank_spanCols, show Z.rank = m from hz]
  have := ker_dim A
  omega

theorem right_inverse {A : Mat F p N} (h : A.rank = p) :
    ∃ B : Mat F N p, A * B = 1 := by
  have ht : Frame Aᵀ := A.rank_transpose.trans h
  obtain ⟨B, hb⟩ := ht.leftInverse
  exact ⟨Bᵀ, by rw [← transpose_transpose A, ← transpose_mul, hb, transpose_one]⟩

theorem rank_deficient_iff {A : Mat F p N} :
    A.rank ≠ p ↔ ∃ a : Fin p → F, a ≠ 0 ∧ a ᵥ* A = 0 := by
  have he : A.rank = p ↔ Function.Injective (fun v => v ᵥ* A) := by
    rw [← rank_transpose]
    change Frame Aᵀ ↔ _
    rw [frame_iff_independent, vecMul_injective_iff, col_transpose]
  rw [ne_eq, he]
  constructor
  · intro h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,he,hne⟩ := h
    exact ⟨x-y, sub_ne_zero.mpr hne, by rw [sub_vecMul, he, sub_self]⟩
  · rintro ⟨a, ha, hz⟩ hi
    exact ha (hi (hz.trans (zero_vecMul _).symm))

theorem splitting_matrices {A : Mat F p N} (hr : A.rank = p) (hn : N = m + p) :
    ∃ (Z : Mat F N m) (B : Mat F N p) (L : Mat F m N), Frame Z ∧
      spanCols Z = LinearMap.ker A.toLin' ∧ A * Z = 0 ∧ A * B = 1 ∧
      L * Z = 1 ∧ L * B = 0 := by
  obtain ⟨Z, hz, he, ha⟩ := kernel_basis hr hn
  obtain ⟨B, hb⟩ := right_inverse hr
  obtain ⟨D, hd⟩ := hz.leftInverse
  exact ⟨Z, B, D - D * B * A, hz, he, ha, hb,
    by rw [Matrix.sub_mul, Matrix.mul_assoc _ A Z, ha, Matrix.mul_zero, sub_zero, hd],
    by rw [Matrix.sub_mul, Matrix.mul_assoc _ A B, hb, Matrix.mul_one, sub_self]⟩

theorem normalize_matrix {A : Mat F m (m+p)} (hr : A.rank = m) :
    ∃ D : Mat F (m+p) (m+p), D.det ≠ 0 ∧
      A * D = beside (1 : Mat F m m) (0 : Mat F m p) := by
  obtain ⟨Z, B, L, _, _, ha, hb, hl, hl'⟩ :=
    splitting_matrices hr (Nat.add_comm m p)
  refine ⟨beside B Z, det_ne_zero_of_left_inverse (B := stack A L) ?_, ?_⟩
  · rw [stack_mul, mul_beside, mul_beside, ha, hb, hl, hl', stack_one]
  · rw [mul_beside, hb, ha]

theorem stack_beside_det {R : Type} [CommRing R] (A : Mat R m m) (B : Mat R m p)
    (D : Mat R p p) :
    (stack (beside A B) (beside 0 D)).det = A.det * D.det := by
  have he : stack (beside A B) (beside (0 : Mat R p m) D) =
      (fromBlocks A B 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;> simp [stack, beside]
  rw [he, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem complementary_factor {Y : Mat ℝ (m+p) p} (hy : Frame Y) :
    ∃ (Z : BasisMat ℝ m p) (c : ℝ), Frame Z ∧
        spanCols Z = LinearMap.ker Yᵀ.toLin' ∧ c ≠ 0 ∧
        ∀ K : Mat RPoly (m+p) p, complementaryDet Z K = C c * (Yᵀ.map C * K).det := by
  obtain ⟨Z, B, L, hz, he, ha, hb, hl, hl'⟩ :=
    splitting_matrices (Y.rank_transpose.trans hy) (m := m) rfl
  have hu : stack L Yᵀ * beside Z B = 1 := by
    rw [stack_mul, mul_beside, mul_beside, ha, hb, hl, hl', stack_one]
  refine ⟨Z, (beside Z B).det, hz, he, det_ne_zero_of_left_inverse hu, ?_⟩
  intro K
  have hc : C (beside Z B).det * ((stack L Yᵀ).map C).det = (1 : RPoly) := by
    rw [mul_comm, ← det_map_ring, ← Matrix.det_mul, ← Matrix.map_mul, hu,
      Matrix.map_one _ C_0 C_1, det_one]
  have hd : ((stack L Yᵀ).map C * beside (Z.map C) K).det = (Yᵀ.map C * K).det := by
    rw [map_stack, stack_mul, mul_beside, mul_beside, ← Matrix.map_mul, ← Matrix.map_mul,
      hl, ha, Matrix.map_one _ C_0 C_1, Matrix.map_zero _ C_0, stack_beside_det, det_one, one_mul]
  rw [complementaryDet, ← hd, Matrix.det_mul, ← mul_assoc, hc, one_mul]

end CriticalFeedback
