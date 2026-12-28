module

public import Solution.Frames
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered minors and normalized coordinates

An expansion using all ordered tuples avoids choices of signs. Sorting is
needed only to pass between ordered minors and increasing Plücker indices.
In a chart with identity pivot rows, replacing a single pivot row recovers
the corresponding entry of a frame.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {R F : Type} {m N p : ℕ}

section Ring
variable [CommRing R]

theorem det_mul_expand (A : Mat R m N) (B : Mat R N m) :
    (A * B).det = ∑ I : Fin m → Fin N, (A.submatrix id I).det * ∏ i, B (I i) i := by
  classical
  simp only [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, mul_assoc]
  rfl

theorem det_mul_expand_rows (A : Mat R m N) (B : Mat R N m) :
    (A * B).det = ∑ I : Fin m → Fin N, (∏ i, A i (I i)) * (B.submatrix I id).det := by
  rw [← det_transpose, transpose_mul, det_mul_expand]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← transpose_submatrix, det_transpose, mul_comm]
  rfl

theorem det_submatrix_mul (Y : Mat R N m) (D : Mat R m m) (r : Fin m → Fin N) :
    ((Y * D).submatrix r id).det = D.det * (Y.submatrix r id).det := by
  rw [submatrix_mul _ _ r id id Function.bijective_id, submatrix_id_id,
    Matrix.det_mul, mul_comm]

theorem det_submatrix_repeated (Y : Mat R N m) {r : Fin m → Fin N}
    (hr : ¬ Function.Injective r) : (Y.submatrix r id).det = 0 := by
  unfold Function.Injective at hr
  push Not at hr
  obtain ⟨i, j, hij, hn⟩ := hr
  exact det_zero_of_row_eq hn (by funext k; simp [hij])

theorem det_replace_pivot {Y : Mat R N m} {r : Fin m → Fin N}
    (hr : Y.submatrix r id = 1) (i : Fin N) (j : Fin m) :
    (Y.submatrix (Function.update r j i) id).det = Y i j := by
  have he : Y.submatrix (Function.update r j i) id =
      (Y.submatrix r id).updateRow j (Y i) := by
    ext k l
    by_cases h : k = j <;> simp [h, Matrix.updateRow_apply]
  have h := Matrix.det_updateRow_sum (1 : Mat R m m) j (Y i)
  rw [← Matrix.vecMul_eq_sum, vecMul_one, det_one, smul_eq_mul, mul_one] at h
  rwa [he, hr]

theorem sign_cast_ne_zero [Nontrivial R] (σ : Equiv.Perm (Fin m)) :
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) ≠ 0 :=
  (show IsUnit (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) from
    (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)).ne_zero

theorem sorted_minor (Y : Mat R N m) (r : Fin m → Fin N) :
    (Y.submatrix (r ∘ Tuple.sort r) id).det =
      (↑(↑(Equiv.Perm.sign (Tuple.sort r)) : ℤ) : R) * (Y.submatrix r id).det :=
  Matrix.det_permute (Tuple.sort r) (Y.submatrix r id)

end Ring

section Field
variable [Field F]

theorem Frame.leftInverse {Y : Mat F N m} (h : Frame Y) : ∃ B : Mat F m N, B * Y = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Y.toLin'
    (LinearMap.ker_eq_bot.mpr (frame_iff_injective.mp h))
  refine ⟨Matrix.toLin'.symm g, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, hg, Matrix.toLin'_one]

theorem Frame.minor_ne_zero {Y : Mat F N m} (h : Frame Y) :
    ∃ r : Fin m → Fin N, (Y.submatrix r id).det ≠ 0 := by
  obtain ⟨B, hb⟩ := h.leftInverse
  have hd : (B * Y).det ≠ 0 := by simp [hb]
  rw [det_mul_expand_rows] at hd
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact ⟨r, right_ne_zero_of_mul hr⟩

theorem exists_minor_of_rank {A : Mat F m N} (h : A.rank = m) :
    ∃ I : Fin m → Fin N, minor A I ≠ 0 := by
  have ht : Frame Aᵀ := (rank_transpose A).trans h
  obtain ⟨I, hi⟩ := ht.minor_ne_zero
  exact ⟨I, by rwa [← transpose_submatrix, det_transpose] at hi⟩

/-- The coordinate formula is valid over every field. -/
@[expose] def normalizedBasis (Y : Mat F N m) (r : Fin m → Fin N) : Mat F N m :=
  Y * (Y.submatrix r id)⁻¹

theorem normalizedBasis_rows {Y : Mat F N m} {r : Fin m → Fin N}
    (h : (Y.submatrix r id).det ≠ 0) : (normalizedBasis Y r).submatrix r id = 1 := by
  rw [normalizedBasis, submatrix_mul _ _ r id id Function.bijective_id, submatrix_id_id,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]

theorem normalizedBasis_span {Y : Mat F N m} {r : Fin m → Fin N}
    (h : (Y.submatrix r id).det ≠ 0) : spanCols (normalizedBasis Y r) = spanCols Y :=
  spanCols_mul _ (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr h)).ne_zero

theorem normalizedBasis_entry {Y : Mat F N m} {r : Fin m → Fin N}
    (h : (Y.submatrix r id).det ≠ 0) (i : Fin N) (j : Fin m) :
    normalizedBasis Y r i j =
      (Y.submatrix r id).det⁻¹ * (Y.submatrix (Function.update r j i) id).det := by
  rw [← det_replace_pivot (normalizedBasis_rows h), normalizedBasis, det_submatrix_mul,
    det_nonsing_inv, Ring.inverse_eq_inv]

theorem normalizedBasis_unique {Y Z : Mat F N m} {r : Fin m → Fin N}
    (hy : Y.submatrix r id = 1) (hz : Z.submatrix r id = 1)
    (he : spanCols Y = spanCols Z) : Y = Z := by
  obtain ⟨D, rfl⟩ := spanCols_le_iff_mul.mp he.ge
  rw [submatrix_mul _ _ r id id Function.bijective_id, submatrix_id_id, hy, Matrix.one_mul] at hz
  rw [hz, Matrix.mul_one]

namespace Degree

theorem plucker_exists {Y : Mat F N m} (h : Frame Y) : ∃ I, plucker Y I ≠ 0 := by
  obtain ⟨r, hr⟩ := h.minor_ne_zero
  have hi : Function.Injective r := by
    exact of_not_not fun h => hr (det_submatrix_repeated _ h)
  refine ⟨⟨_, (Tuple.monotone_sort r).strictMono_of_injective
    (hi.comp (Tuple.sort r).injective)⟩, ?_⟩
  exact (sorted_minor Y r).trans_ne (mul_ne_zero (sign_cast_ne_zero _) hr)

theorem plucker_mul (Y : Mat F N m) (D : Mat F m m) (I : Pivot m N) :
    plucker (Y * D) I = D.det * plucker Y I := det_submatrix_mul _ _ _

theorem proportional_all {Y Z : Mat F N m} {c : F}
    (h : ∀ I, plucker Z I = c * plucker Y I) (r : Fin m → Fin N) :
    (Z.submatrix r id).det = c * (Y.submatrix r id).det := by
  by_cases hr : Function.Injective r
  · have hm := (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)
    have he := h ⟨_, hm⟩
    change (Z.submatrix (r ∘ Tuple.sort r) id).det =
      c * (Y.submatrix (r ∘ Tuple.sort r) id).det at he
    rw [sorted_minor, sorted_minor, mul_left_comm c] at he
    exact mul_left_cancel₀ (sign_cast_ne_zero _) he
  · rw [det_submatrix_repeated Z hr, det_submatrix_repeated Y hr, mul_zero]

theorem span_iff_proportional {Y Z : Mat F N m} (hy : Frame Y) (hz : Frame Z) :
    spanCols Y = spanCols Z ↔ ∃ c : F, c ≠ 0 ∧ ∀ I, plucker Z I = c * plucker Y I := by
  constructor
  · intro he
    obtain ⟨D, hd, rfl⟩ := (change_basis hz).mp he
    exact ⟨D.det, hd, plucker_mul Y D⟩
  · rintro ⟨c, hc, he⟩
    obtain ⟨r, hr⟩ := hy.minor_ne_zero
    have hr' := (proportional_all he r).trans_ne (mul_ne_zero hc hr)
    have hu : normalizedBasis Y r = normalizedBasis Z r := by
      ext i j
      rw [normalizedBasis_entry hr, normalizedBasis_entry hr', proportional_all he,
        proportional_all he, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hc]
    rw [← normalizedBasis_span hr, ← normalizedBasis_span hr', hu]

variable {k : ℕ}

theorem equations_mul (H : Forms F m N k) (Y : Mat F N m) (D : Mat F m m) :
    equations H (Y * D) = D.det • equations H Y := by
  ext i
  simp only [equations, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, plucker_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem equations_equiv (H : Forms F m N k) {Y Z : Mat F N m} (hz : Frame Z)
    (he : spanCols Y = spanCols Z) : equations H Y = 0 ↔ equations H Z = 0 := by
  obtain ⟨D, hd, rfl⟩ := (change_basis hz).mp he
  rw [equations_mul, smul_eq_zero, or_iff_right hd]

theorem pluckerCoordinates : PluckerCoordinates := by
  intro F _ m N _ _ Y hy
  exact ⟨plucker_exists hy, plucker_mul Y, fun _ hz => span_iff_proportional hy hz,
    fun _ H _ hz => equations_equiv H hz⟩

end Degree
end Field
end CriticalFeedback
