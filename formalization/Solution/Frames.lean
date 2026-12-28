module

public import Solution.Extended
public import Support.Grassmann

/-!
# Frames and the orthogonal projector model

We use the same construction over the real and the complex numbers. A column
basis of any subspace may be chosen orthonormally after transporting the
coordinate space to the Euclidean norm. Equality of column spaces is handled
over an arbitrary field and does not require either basis to be orthonormal.
-/

public section
noncomputable section
open Matrix Topology

namespace CriticalFeedback

variable {F : Type} {m n N p : ℕ}

section Field
variable [Field F]

@[simp] theorem finrank_spanCols (Y : Mat F N m) :
    Module.finrank F (spanCols Y) = Y.rank := rfl

theorem spanCols_eq (Y : Mat F N m) :
    spanCols Y = Submodule.span F (Set.range Y.col) := Y.range_toLin'

theorem col_mem_spanCols (Y : Mat F N m) (j : Fin m) : Y.col j ∈ spanCols Y := by
  rw [spanCols_eq]
  exact Submodule.subset_span (Set.mem_range_self j)

theorem spanCols_le {Y : Mat F N m} {W : Submodule F (Fin N → F)} :
    spanCols Y ≤ W ↔ ∀ j, Y.col j ∈ W := by
  rw [spanCols_eq, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem frame_iff_independent {Y : Mat F N m} : Frame Y ↔ LinearIndependent F Y.col := by
  rw [Frame, rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

theorem frame_iff_injective {Y : Mat F N m} : Frame Y ↔ Function.Injective Y.mulVec :=
  frame_iff_independent.trans Matrix.mulVec_injective_iff.symm

theorem frame_iff_det {D : Mat F m m} : Frame D ↔ D.det ≠ 0 := by
  rw [frame_iff_injective, Matrix.mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

theorem frame_of_submatrix {Y : Mat F N m} {r : Fin m → Fin N}
    (h : (Y.submatrix r id).det ≠ 0) : Frame Y :=
  Nat.le_antisymm Y.rank_le_width ((frame_iff_det.mpr h).symm.le.trans (Y.rank_submatrix_le r id))

theorem frame_stack (K : Mat F p m) : Frame (stack (1 : Mat F m m) K) :=
  frame_of_submatrix (r := Fin.castAdd p) (by change (upper (stack 1 K)).det ≠ 0; simp)

theorem frame_graph (K : Gain m p) : Frame (graph K) := frame_stack _

theorem spanCols_mul_le (Y : Mat F N m) (D : Mat F m n) : spanCols (Y * D) ≤ spanCols Y :=
  spanCols_le.mpr fun j => ⟨D.col j, rfl⟩

theorem spanCols_le_iff_mul {Z : Mat F N n} {Y : Mat F N m} :
    spanCols Z ≤ spanCols Y ↔ ∃ D : Mat F m n, Z = Y * D := by
  constructor
  · intro h
    have ht : ∀ j, ∃ v, Y.toLin' v = Z.col j := spanCols_le.mp h
    choose v hv using ht
    refine ⟨.of (fun i j => v j i), ?_⟩
    ext i j
    exact congrFun (hv j).symm i
  · rintro ⟨D, rfl⟩
    exact spanCols_mul_le _ _

theorem spanCols_mul {D : Mat F m m} (Y : Mat F N m) (h : D.det ≠ 0) :
    spanCols (Y * D) = spanCols Y :=
  Submodule.eq_of_le_of_finrank_le (spanCols_mul_le _ _)
    (rank_mul_eq_left_of_det_ne_zero D Y h).symm.le

theorem Frame.mul {Y : Mat F N m} (hY : Frame Y) {D : Mat F m m} (h : D.det ≠ 0) :
    Frame (Y * D) := (rank_mul_eq_left_of_det_ne_zero D Y h).trans hY

theorem Frame.right {Y : Mat F N m} {D : Mat F m m} (h : Frame (Y * D)) :
    D.det ≠ 0 :=
  frame_iff_det.mp (Nat.le_antisymm D.rank_le_width (h.symm.le.trans (rank_mul_le_right _ _)))

theorem change_basis {Y Z : Mat F N m} (hz : Frame Z) :
    spanCols Y = spanCols Z ↔ ∃ D : Mat F m m, D.det ≠ 0 ∧ Z = Y * D := by
  constructor
  · intro h
    obtain ⟨D, rfl⟩ := spanCols_le_iff_mul.mp h.ge
    exact ⟨D, hz.right, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact (spanCols_mul _ hD).symm

theorem projector_fix {Q : Mat F N N} {Y : Mat F N m}
    (hq : Q * Q = Q) (h : spanCols Y ≤ spanCols Q) : Q * Y = Y := by
  obtain ⟨D, rfl⟩ := spanCols_le_iff_mul.mp h
  rw [← Matrix.mul_assoc, hq]

end Field

section Orthogonal
variable [RCLike F]

@[expose] def orthFrames (F : Type) [RCLike F] (m N : ℕ) : Set (Mat F N m) :=
  {Y | Yᴴ * Y = 1}

@[expose] def orthProjectors (F : Type) [RCLike F] (m N : ℕ) : Set (Mat F N N) :=
  {Q | Qᴴ = Q ∧ Q * Q = Q ∧ Q.rank = m}

theorem orthFrame_frame {Y : Mat F N m} (h : Yᴴ * Y = 1) : Frame Y := by
  have ht := rank_mul_le_right Yᴴ Y
  rw [h, rank_one, Fintype.card_fin] at ht
  exact Nat.le_antisymm Y.rank_le_width ht

theorem gram_entry (Y : Mat F N m) (i j : Fin m) :
    (Yᴴ * Y) i j =
      inner F (WithLp.toLp 2 (Y.col i) : EuclideanSpace F (Fin N)) (WithLp.toLp 2 (Y.col j)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem orthFrame_exists (W : Planes F m N) :
    ∃ Y ∈ orthFrames F m N, spanCols Y = W.val := by
  let e := WithLp.linearEquiv 2 F (Fin N → F)
  let P : Submodule F (EuclideanSpace F (Fin N)) := W.val.map e.symm.toLinearMap
  have hP : Module.finrank F P = m := (e.symm.finrank_map_eq W.val).trans W.property
  let b := (stdOrthonormalBasis F P).reindex (finCongr hP)
  let Y : Mat F N m := .of fun i j => (b j).val i
  have hy : Yᴴ * Y = 1 := by
    ext i j
    rw [gram_entry, Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨Y, hy, Submodule.eq_of_le_of_finrank_le (spanCols_le.mpr ?_) ?_⟩
  · intro j
    have ht := (b j).property
    change (b j).val ∈ W.val.map e.symm.toLinearMap at ht
    rw [Submodule.map_equiv_eq_comap_symm] at ht
    exact ht
  · exact W.property.le.trans (orthFrame_frame hy).symm.le

theorem orthProjector_of_basis {Y : Mat F N m} (h : Yᴴ * Y = 1) :
    Y * Yᴴ ∈ orthProjectors F m N ∧ spanCols (Y * Yᴴ) = spanCols Y := by
  have he : (Y * Yᴴ) * Y = Y := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  have hs : spanCols (Y * Yᴴ) = spanCols Y :=
    le_antisymm (spanCols_mul_le _ _) (spanCols_le_iff_mul.mpr ⟨Y, he.symm⟩)
  refine ⟨⟨by simp, by rw [← Matrix.mul_assoc, he], ?_⟩, hs⟩
  rw [← finrank_spanCols, hs, finrank_spanCols]
  exact orthFrame_frame h

theorem orthProjector_unique {Q R : Mat F N N} (hq : Q ∈ orthProjectors F m N)
    (hr : R ∈ orthProjectors F m N) (h : spanCols Q = spanCols R) : Q = R := by
  have he := congrArg Matrix.conjTranspose (projector_fix hq.2.1 h.ge)
  rw [conjTranspose_mul, hq.1, hr.1, projector_fix hr.2.1 h.le] at he
  exact he

theorem orthProjector_exists (W : Planes F m N) :
    ∃! Q, Q ∈ orthProjectors F m N ∧ spanCols Q = W.val := by
  obtain ⟨Y, hy, he⟩ := orthFrame_exists W
  obtain ⟨hq, hq'⟩ := orthProjector_of_basis hy
  exact ⟨_, ⟨hq, hq'.trans he⟩, fun R hr =>
    orthProjector_unique hr.1 hq (hr.2.trans (hq'.trans he).symm)⟩

theorem orthProjectors_surj {Q : Mat F N N} (hq : Q ∈ orthProjectors F m N) :
    ∃ Y ∈ orthFrames F m N, Y * Yᴴ = Q := by
  obtain ⟨Y, hy, he⟩ := orthFrame_exists (⟨spanCols Q, hq.2.2⟩ : Planes F m N)
  obtain ⟨hr, hr'⟩ := orthProjector_of_basis hy
  exact ⟨Y, hy, orthProjector_unique hr hq (hr'.trans he)⟩

theorem orthFrames_entry {Y : Mat F N m} (hy : Yᴴ * Y = 1) (i : Fin N) (j : Fin m) :
    ‖Y i j‖ ≤ 1 := by
  let x : EuclideanSpace F (Fin N) := WithLp.toLp 2 (Y.col j)
  have h : inner F x x = 1 := (gram_entry Y j j).symm.trans (by simp [hy])
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_one (K := F)] at h
  have he : ‖x‖ ^ 2 = 1 := RCLike.ofReal_injective h
  exact (PiLp.norm_apply_le x i).trans (by nlinarith)

theorem compact_matrix_box (r : ℝ) : IsCompact {Y : Mat F N m | ∀ i j, ‖Y i j‖ ≤ r} := by
  have h : IsCompact {x : Fin N → Fin m → F | ∀ i j, x i j ∈ Metric.closedBall 0 r} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hc : Continuous (fun x : Fin N → Fin m → F => Matrix.of x) :=
    continuous_matrix fun i j => continuous_apply_apply i j
  convert h.image hc using 1
  ext Y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun hy => ⟨Y, hy, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩

theorem compact_orthFrames : IsCompact (orthFrames F m N) :=
  (compact_matrix_box 1).of_isClosed_subset
    (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const)
    (fun _ h => orthFrames_entry h)

theorem compact_orthProjectors : IsCompact (orthProjectors F m N) := by
  have h : orthProjectors F m N = (fun Y => Y * Yᴴ) '' orthFrames F m N :=
    Set.ext fun _ => ⟨orthProjectors_surj, by rintro ⟨Y, hy, rfl⟩; exact (orthProjector_of_basis hy).1⟩
  rw [h]
  exact compact_orthFrames.image (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)

theorem quotient_orthProjectors :
    ∃ π : ↥(orthFrames F m N) → ↥(orthProjectors F m N),
      IsQuotientMap π ∧ (∀ Y, (π Y).val = Y.val * Y.valᴴ) ∧
      ∀ Y Z, π Y = π Z ↔ spanCols Y.val = spanCols Z.val := by
  let π : ↥(orthFrames F m N) → ↥(orthProjectors F m N) := fun Y =>
    ⟨_, (orthProjector_of_basis Y.property).1⟩
  have hπ : Continuous π :=
    (continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_conjTranspose).subtype_mk _
  have hs : Function.Surjective π := by
    intro Q
    obtain ⟨Y, hy, he⟩ := orthProjectors_surj Q.property
    exact ⟨⟨Y, hy⟩, Subtype.ext he⟩
  have := isCompact_iff_compactSpace.mp (compact_orthFrames (F := F) (m := m) (N := N))
  refine ⟨π, hπ.isClosedMap.isQuotientMap hπ hs, fun _ => rfl, ?_⟩
  intro Y Z
  have he (U : ↥(orthFrames F m N)) : spanCols (π U).val = spanCols U.val :=
    (orthProjector_of_basis U.property).2
  rw [← he Y, ← he Z]
  exact ⟨fun h => by rw [h],
    fun h => Subtype.ext (orthProjector_unique (π Y).property (π Z).property h)⟩

theorem normalize_frame {Y : Mat F N m} (hy : Frame Y) :
    ∃ D : Mat F m m, D.det ≠ 0 ∧ Y * D ∈ orthFrames F m N := by
  obtain ⟨Z, hz, he⟩ := orthFrame_exists (⟨spanCols Y, hy⟩ : Planes F m N)
  obtain ⟨D, hd, e⟩ := (change_basis (orthFrame_frame hz)).mp he.symm
  exact ⟨D, hd, e ▸ hz⟩

end Orthogonal

theorem orthFrames_real : orthFrames ℝ m N = stiefel m N := by
  simp [orthFrames, stiefel, conjTranspose_eq_transpose_of_trivial]

theorem orthProjectors_real : orthProjectors ℝ m N = projectors m N := by
  simp [orthProjectors, projectors, conjTranspose_eq_transpose_of_trivial]

theorem compact_stiefel : IsCompact (stiefel m N) := orthFrames_real ▸ compact_orthFrames

theorem compact_projectors : IsCompact (projectors m N) :=
  orthProjectors_real ▸ compact_orthProjectors

theorem stiefel_frame {Y : Mat ℝ N m} (h : Y ∈ stiefel m N) : Frame Y :=
  orthFrame_frame (by rw [conjTranspose_eq_transpose_of_trivial]; exact h)

theorem stiefel_projector {Y : Mat ℝ N m} (h : Y ∈ stiefel m N) :
    Y * Yᵀ ∈ projectors m N ∧ spanCols (Y * Yᵀ) = spanCols Y := by
  rw [← orthFrames_real] at h
  simpa only [orthProjectors_real, conjTranspose_eq_transpose_of_trivial] using
    orthProjector_of_basis h

theorem projector_unique {Q R : Mat ℝ N N} (hq : Q ∈ projectors m N)
    (hr : R ∈ projectors m N) (h : spanCols Q = spanCols R) : Q = R := by
  rw [← orthProjectors_real] at hq hr
  exact orthProjector_unique hq hr h

theorem normalize_real {Y : Mat ℝ N m} (hy : Frame Y) :
    ∃ D : Mat ℝ m m, D.det ≠ 0 ∧ Y * D ∈ stiefel m N := by
  rw [← orthFrames_real]
  exact normalize_frame hy

theorem grassmannModel : GrassmannModel := by
  intro m p _ _
  refine ⟨compact_projectors, compact_stiefel, ?_, fun _ h => ⟨stiefel_frame h, stiefel_projector h⟩,
    fun _ => normalize_real, fun _ _ _ h => change_basis h⟩
  intro W
  rw [← orthProjectors_real, ← orthFrames_real]
  exact ⟨orthProjector_exists W, orthFrame_exists W⟩

end CriticalFeedback
