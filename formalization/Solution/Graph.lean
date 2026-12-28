module

public import Solution.Frames

/-!
# The graph cell, its topology and its boundary

Every full real basis defines a projector by the Gram formula. Perturbing
the first square block by a scalar multiple of the identity gives graphs
off a finite set of scalars, and their projectors tend to the given one.
On the graph cell the gain can be read off continuously from the first
columns of the projector. This same recovery map works on arbitrary bases.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback

variable {m n N p : ℕ}

theorem mat_mul_at {X F : Type} [TopologicalSpace X] [TopologicalSpace F] [Field F]
    [IsTopologicalRing F] {A : X → Mat F N m} {B : X → Mat F m n} {x : X}
    (ha : ContinuousAt A x) (hb : ContinuousAt B x) :
    ContinuousAt (fun y => A y * B y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (ha.prodMk hb)

theorem mat_inv_at {X F : Type} [TopologicalSpace X] [TopologicalSpace F] [Field F]
    [IsTopologicalRing F] [ContinuousInv₀ F] {A : X → Mat F m m} {x : X}
    (ha : ContinuousAt A x) (h : (A x).det ≠ 0) :
    ContinuousAt (fun y => (A y)⁻¹) x :=
  (continuousAt_matrix_inv (A x) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)).comp ha

theorem continuous_stack {X F : Type} [TopologicalSpace X] [TopologicalSpace F]
    {H : X → Mat F m n} {J : X → Mat F p n} (hh : Continuous H) (hj : Continuous J) :
    Continuous (fun x => stack (H x) (J x)) := by
  apply continuous_matrix
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl k => simpa [stack] using hh.matrix_elem k j
  | inr k => simpa [stack] using hj.matrix_elem k j

theorem continuous_graph : Continuous (graph (m := m) (p := p)) :=
  continuous_stack continuous_const continuous_id

theorem continuous_sizeSq : Continuous (sizeSq (r := m) (c := p)) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).pow 2

@[expose] def basisProjector (Y : Mat ℝ N m) : Mat ℝ N N := Y * (Yᵀ * Y)⁻¹ * Yᵀ

theorem gram_det {Y : Mat ℝ N m} (h : Frame Y) : (Yᵀ * Y).det ≠ 0 :=
  frame_iff_det.mp ((rank_transpose_mul_self Y).trans h)

theorem basisProjector_fix {Y : Mat ℝ N m} (h : Frame Y) : basisProjector Y * Y = Y := by
  rw [basisProjector, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (gram_det h)), Matrix.mul_one]

theorem basisProjector_span {Y : Mat ℝ N m} (h : Frame Y) :
    spanCols (basisProjector Y) = spanCols Y :=
  le_antisymm ((spanCols_mul_le _ _).trans (spanCols_mul_le _ _))
    (spanCols_le_iff_mul.mpr ⟨Y, (basisProjector_fix h).symm⟩)

theorem basisProjector_mem {Y : Mat ℝ N m} (h : Frame Y) : basisProjector Y ∈ projectors m N := by
  refine ⟨?_, ?_, ?_⟩
  · simp [basisProjector, transpose_nonsing_inv, Matrix.mul_assoc]
  · conv_lhs => rhs; unfold basisProjector
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, basisProjector_fix h]
    rfl
  · rw [← finrank_spanCols, basisProjector_span h, finrank_spanCols]
    exact h

theorem continuousAt_basisProjector {Y : Mat ℝ N m} (h : Frame Y) :
    ContinuousAt basisProjector Y :=
  mat_mul_at (mat_mul_at continuousAt_id
    (mat_inv_at (continuous_id.matrix_transpose.matrix_mul continuous_id).continuousAt (gram_det h)))
    continuous_id.matrix_transpose.continuousAt

theorem graphProjector_mem (K : Gain m p) : graphProjector K ∈ graphPlanes m p :=
  ⟨basisProjector_mem (frame_graph K), K, basisProjector_span (frame_graph K)⟩

theorem continuous_graphProjector : Continuous (graphProjector (m := m) (p := p)) :=
  continuous_iff_continuousAt.mpr fun K =>
    (continuousAt_basisProjector (frame_graph K)).comp continuous_graph.continuousAt

theorem graphPlanes_iff {Q : Mat ℝ (m+p) (m+p)} :
    Q ∈ graphPlanes m p ↔ ∃ K : Gain m p, Q = graphProjector K := by
  constructor
  · rintro ⟨hq, K, he⟩
    exact ⟨K, projector_unique hq (graphProjector_mem K).1
      (he.trans (basisProjector_span (frame_graph K)).symm)⟩
  · rintro ⟨K, rfl⟩
    exact graphProjector_mem K

@[expose] def recover (Y : BasisMat ℝ m p) : Gain m p := lower Y * (upper Y)⁻¹

theorem recover_at {Y : BasisMat ℝ m p} (h : (upper Y).det ≠ 0) :
    ContinuousAt recover Y :=
  mat_mul_at continuous_lower.continuousAt (mat_inv_at continuous_upper.continuousAt h)

theorem span_graph {Y : BasisMat ℝ m p} (h : (upper Y).det ≠ 0) :
    spanCols Y = spanCols (graph (recover Y)) := by
  calc
    _ = spanCols (graph (recover Y) * upper Y) := congrArg spanCols (eq_graph_mul h)
    _ = _ := spanCols_mul _ h

theorem recover_graph {Y : BasisMat ℝ m p} {K : Gain m p} (hy : Frame Y)
    (h : spanCols Y = spanCols (graph K)) : (upper Y).det ≠ 0 ∧ recover Y = K := by
  obtain ⟨D, hd, rfl⟩ := (change_basis hy).mp h.symm
  simp [recover, hd, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd)]

theorem graph_basis_iff {Y : BasisMat ℝ m p} (hy : Frame Y) :
    (upper Y).det ≠ 0 ↔ ∃ K : Gain m p, spanCols Y = spanCols (graph K) :=
  ⟨fun h => ⟨_, span_graph h⟩, fun ⟨_, h⟩ => (recover_graph hy h).1⟩

@[expose] def firstCols (Q : Mat ℝ (m+p) (m+p)) : BasisMat ℝ m p :=
  Q.submatrix id (Fin.castAdd p)

theorem firstCols_graphProjector (K : Gain m p) :
    firstCols (graphProjector K) = graph K * ((graph K)ᵀ * graph K)⁻¹ := by
  change (graph K * ((graph K)ᵀ * graph K)⁻¹ * (graph K)ᵀ).submatrix _ _ = _
  rw [submatrix_mul _ _ id id _ Function.bijective_id, submatrix_id_id, ← transpose_submatrix]
  change graph K * _ * (upper (graph K))ᵀ = _
  rw [upper_graph, transpose_one, Matrix.mul_one]

theorem firstCols_graph_inv (K : Gain m p) :
    (upper (firstCols (graphProjector K))).det ≠ 0 ∧ recover (firstCols (graphProjector K)) = K := by
  have hd := (isUnit_nonsing_inv_det _
    (isUnit_iff_ne_zero.mpr (gram_det (frame_graph K)))).ne_zero
  rw [firstCols_graphProjector]
  exact recover_graph ((frame_graph K).mul hd) (spanCols_mul _ hd)

theorem graphPlanes_open_criterion {Q : Mat ℝ (m+p) (m+p)} (hq : Q ∈ projectors m (m+p)) :
    Q ∈ graphPlanes m p ↔ (upper (firstCols Q)).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨K, rfl⟩ := graphPlanes_iff.mp h
    exact (firstCols_graph_inv K).1
  · intro h
    have he : spanCols (firstCols Q) = spanCols Q := by
      refine Submodule.eq_of_le_of_finrank_le (spanCols_le.mpr ?_) ?_
      · intro j
        exact col_mem_spanCols Q (Fin.castAdd p j)
      · exact hq.2.2.le.trans (frame_of_submatrix h).symm.le
    exact ⟨hq, _, he.symm.trans (span_graph h)⟩

theorem continuous_firstCols : Continuous (firstCols (m := m) (p := p)) :=
  continuous_id.matrix_submatrix _ _

@[expose] def graphHomeomorph (m p : ℕ) : Gain m p ≃ₜ ↥(graphPlanes m p) where
  toFun K := ⟨_, graphProjector_mem K⟩
  invFun Q := recover (firstCols Q.val)
  left_inv K := (firstCols_graph_inv K).2
  right_inv Q := by
    apply Subtype.ext
    change graphProjector (recover (firstCols Q.val)) = Q.val
    obtain ⟨K, he⟩ := graphPlanes_iff.mp Q.property
    rw [he, (firstCols_graph_inv K).2]
  continuous_toFun := continuous_graphProjector.subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun Q =>
    ((recover_at ((graphPlanes_open_criterion Q.property.1).mp Q.property)).comp
      continuous_firstCols.continuousAt).comp continuous_subtype_val.continuousAt

theorem realPlaneTopology : RealPlaneTopology := by
  intro m p _ _
  refine ⟨?_, ?_, fun K => ⟨gram_det (frame_graph K), basisProjector_span (frame_graph K)⟩,
    graphHomeomorph m p, fun _ => rfl⟩
  · rw [← orthFrames_real, ← orthProjectors_real]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (quotient_orthProjectors (F := ℝ) (m := m) (N := m+p))
  · simp_rw [graphPlanes_open_criterion (Subtype.property _)]
    exact isOpen_ne_fun ((continuous_upper.comp (continuous_firstCols.comp
      continuous_subtype_val)).matrix_det) continuous_const

theorem eventually_eval_ne {F : Type} [Field F] [TopologicalSpace F] [T1Space F]
    {f : Polynomial F} (hf : f ≠ 0) (a : F) : ∀ᶠ t in 𝓝[≠] a, f.eval t ≠ 0 :=
  nhdsNE_le_cofinite a (finite_setOfPred_isRoot hf).compl_mem_cofinite

theorem perturb_upper (Y : BasisMat ℝ m p) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, (upper (t • graph (0 : Gain m p) + Y)).det ≠ 0 := by
  filter_upwards [eventually_eval_ne (-upper Y).charpoly_monic.ne_zero 0] with t ht
  rw [Matrix.eval_charpoly, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal] at ht
  change (t • upper (graph (0 : Gain m p)) + upper Y).det ≠ 0
  rwa [upper_graph]

theorem closure_graphPlanes (m p : ℕ) : closure (graphPlanes m p) = projectors m (m+p) := by
  refine Set.Subset.antisymm (closure_minimal (fun _ h => h.1) compact_projectors.isClosed) ?_
  intro Q hq
  obtain ⟨Y, hy, he⟩ := orthProjectors_surj (m := m) (F := ℝ)
    (by rwa [orthProjectors_real] : Q ∈ orthProjectors ℝ m (m+p))
  have hY : Frame Y := orthFrame_frame hy
  have hQ : basisProjector Y = Q := by
    exact projector_unique (basisProjector_mem hY) hq ((basisProjector_span hY).trans
      ((orthProjector_of_basis hy).2.symm.trans (congrArg spanCols he)))
  let Z : ℝ → BasisMat ℝ m p := fun t => t • graph (0 : Gain m p) + Y
  have hz : Tendsto Z (𝓝[≠] 0) (𝓝 Y) := by
    have hc : Continuous Z := (continuous_id.smul continuous_const).add continuous_const
    simpa [Z] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [← hQ]
  apply mem_closure_of_tendsto ((continuousAt_basisProjector hY).tendsto.comp hz)
  filter_upwards [perturb_upper Y] with t ht
  have hf : Frame (Z t) := frame_of_submatrix ht
  exact ⟨basisProjector_mem hf, _, (basisProjector_span hf).trans (span_graph ht)⟩

theorem graphClosure : GraphClosure := by
  intro m p _ _
  exact ⟨closure_graphPlanes _ _, fun K => ⟨frame_graph K, upper_graph K, lower_graph K⟩,
    fun _ h => ⟨graph_basis_iff h, eq_graph_mul⟩⟩

theorem graphLimits : GraphLimits := by
  intro m p _ _ K Y h
  constructor
  · have : FirstCountableTopology (BasisMat ℝ m p) :=
      inferInstanceAs (FirstCountableTopology (Fin (m+p) → Fin m → ℝ))
    obtain ⟨Z, hz, φ, hφ, ht⟩ := compact_stiefel.tendsto_subseq (x := Y) (fun i => (h i).1)
    exact ⟨φ, Z, hφ, hz, ht⟩
  · intro hinf φ Z hφ ht
    by_contra hz
    have hrec : ∀ i, recover (Y i) = K i := fun i =>
      (recover_graph (stiefel_frame (h i).1) (h i).2).2
    have hb := (continuous_sizeSq.continuousAt.comp (recover_at hz)).tendsto.comp ht
    have htop := hinf.comp hφ.tendsto_atTop
    obtain ⟨i, hi, hi'⟩ := ((hb.eventually_lt_const (lt_add_one _)).and
      (htop.eventually (eventually_ge_atTop (sizeSq (recover Z) + 1)))).exists
    change sizeSq (recover (Y (φ i))) < sizeSq (recover Z) + 1 at hi
    rw [hrec] at hi
    exact hi.not_ge hi'

end CriticalFeedback
