module

public import Solution.Pivot

/-!
# Highest pivot sets and echelon coordinates

Maximizing the sum of the indices of a nonzero minor forces the normalized
columns to vanish above their pivots. The determinant expansion and an
initial-interval argument then give componentwise maximality. This also
works over fields other than the complex numbers.
-/

public section
noncomputable section
open Matrix Finset
open scoped Classical

namespace CriticalFeedback.Degree

variable {F : Type} [Field F] {m N : ℕ} {I J : Pivot m N}

@[expose] def Supported (I : Pivot m N) (Y : Mat F N m) : Prop :=
  ∀ i j, I.val j < i → Y i j = 0

theorem nonzero_transversal {A : Mat F m m} (h : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, A (σ i) i ≠ 0 := by
  rw [det_apply'] at h
  obtain ⟨σ, _, he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i => prod_ne_zero_iff.mp (right_ne_zero_of_mul he) i (mem_univ _)⟩

theorem Supported.below {Y : Mat F N m} (h : Supported I Y)
    (hj : plucker Y J ≠ 0) : Below J I := by
  obtain ⟨σ, hs⟩ := nonzero_transversal hj
  intro j
  obtain ⟨i, hi, hσ⟩ := exists_large_index σ j
  refine (J.property.monotone hσ).trans (le_trans ?_ (I.property.monotone hi))
  exact le_of_not_gt (fun ht => hs i (h _ _ ht))

theorem sort_nonzero {Y : Mat F N m} {r : Fin m → Fin N}
    (h : (Y.submatrix r id).det ≠ 0) :
    ∃ J : Pivot m N, J.val = r ∘ Tuple.sort r ∧ plucker Y J ≠ 0 := by
  have hi : Function.Injective r := of_not_not fun hn => h (det_submatrix_repeated _ hn)
  exact ⟨⟨_, (Tuple.monotone_sort r).strictMono_of_injective (hi.comp (Tuple.sort r).injective)⟩,
    rfl, (sorted_minor Y r).trans_ne (mul_ne_zero (sign_cast_ne_zero _) h)⟩

theorem highest_pivot {Y : Mat F N m} (hy : Frame Y) :
    ∃ I : Pivot m N, plucker Y I ≠ 0 ∧ Supported I (normalizedBasis Y I.val) ∧
      ∀ J, plucker Y J ≠ 0 → Below J I := by
  let s := univ.filter fun I => plucker Y I ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨I,hI⟩ := plucker_exists hy
    exact ⟨I, mem_filter.mpr ⟨mem_univ _, hI⟩⟩
  obtain ⟨I, hi, hmax⟩ := exists_max_image s (fun J => ∑ i, (J.val i).val) hs
  have hI : plucker Y I ≠ 0 := (mem_filter.mp hi).2
  have hu : Supported I (normalizedBasis Y I.val) := by
    intro i j hij
    rw [normalizedBasis_entry hI]
    suffices h : (Y.submatrix (Function.update I.val j i) id).det = 0 by rw [h, mul_zero]
    by_contra hn
    obtain ⟨J,he,hJ⟩ := sort_nonzero hn
    have hm := hmax J (mem_filter.mpr ⟨mem_univ _,hJ⟩)
    rw [he, show (∑ l, ((Function.update I.val j i ∘ Tuple.sort (Function.update I.val j i)) l).val) =
        ∑ l, (Function.update I.val j i l).val from
      Equiv.sum_comp (Tuple.sort _) (fun l => (Function.update I.val j i l).val)] at hm
    apply hm.not_gt
    refine sum_lt_sum ?_ ⟨j, mem_univ _, ?_⟩
    · intro l _
      by_cases hl : l = j
      · rw [hl, Function.update_self]; exact hij.le
      · rw [Function.update_of_ne hl]
    · rw [Function.update_self]; exact hij
  refine ⟨I,hI,hu,fun J hJ => hu.below ?_⟩
  rw [normalizedBasis, plucker_mul]
  exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hI)).ne_zero hJ

theorem supported_in_chart {Y : Mat F N m} (had : AdjacentChart I J)
    (he : Y.submatrix J.val id = 1) (h : ∀ K, plucker Y K ≠ 0 → Below K I) :
    Supported I Y := by
  intro i j hij
  by_contra hn
  let r := Function.update J.val j i
  have ht : (Y.submatrix r id).det ≠ 0 := (det_replace_pivot he i j).trans_ne hn
  obtain ⟨K,hK,hk⟩ := sort_nonzero ht
  obtain ⟨l,hl,hr⟩ := exists_large_index (Tuple.sort r) j
  have hu := ((h K hk) l).trans (I.property.monotone hl)
  rw [hK, Function.comp_apply] at hu
  rcases hr.eq_or_lt with h' | h'
  · rw [← h', show r j = i from Function.update_self _ _ _] at hu
    exact hij.not_ge hu
  · rw [show r (Tuple.sort r l) = J.val (Tuple.sort r l) from
      Function.update_of_ne h'.ne' _ _] at hu
    exact (had.2 j _ h').not_ge hu

variable {Y : Mat ℂ N m}

theorem pivots_unique (h : Pivots Y I) (h' : Pivots Y J) : I = J :=
  (h'.2 I h.1).antisymm (h.2 J h'.1)

theorem pivots_exists_unique (hy : Frame Y) : ∃! I, Pivots Y I := by
  obtain ⟨I,hI,_,he⟩ := highest_pivot hy
  exact ⟨I, ⟨hI,he⟩, fun _ h => pivots_unique h ⟨hI,he⟩⟩

theorem Pivots.frame (h : Pivots Y I) : Frame Y := frame_of_submatrix h.1
theorem Pivots.inSchubert (h : Pivots Y I) : InSchubert Y I := ⟨h.frame, h.2⟩
theorem InSchubert.mono (h : InSchubert Y J) (he : Below J I) :
    InSchubert Y I := ⟨h.1, fun K hk => (h.2 K hk).trans he⟩

theorem InSchubert.mul (h : InSchubert Y I) {D : Mat ℂ m m} (hd : D.det ≠ 0) :
    InSchubert (Y * D) I := by
  refine ⟨h.1.mul hd, fun J hj => h.2 J ?_⟩
  rw [plucker_mul] at hj
  exact right_ne_zero_of_mul hj

theorem Pivots.mul (h : Pivots Y I) {D : Mat ℂ m m} (hd : D.det ≠ 0) :
    Pivots (Y * D) I :=
  ⟨by rw [plucker_mul]; exact mul_ne_zero hd h.1, (h.inSchubert.mul hd).2⟩

theorem chart_rows (I J : Pivot m N) (x : Free I J → ℂ) :
    (chart I J x).submatrix J.val id = 1 := by
  ext i j
  simp [chart, Matrix.one_apply, J.property.injective.eq_iff]

theorem chart_frame (I J : Pivot m N) (x : Free I J → ℂ) : Frame (chart I J x) :=
  frame_of_submatrix (r := J.val) (by rw [chart_rows, det_one]; exact one_ne_zero)

theorem chart_supported (h : Below J I) (x : Free I J → ℂ) : Supported I (chart I J x) := by
  intro i j ht
  have hn : i ≠ J.val j := ((h j).trans_lt ht).ne'
  simp [chart, hn, ht.not_ge]

theorem chart_schubert (h : Below J I) (x : Free I J → ℂ) : InSchubert (chart I J x) I :=
  ⟨chart_frame _ _ _, fun _ => (chart_supported h x).below⟩

theorem chart_pivots (I : Pivot m N) (x : Free I I → ℂ) : Pivots (chart I I x) I :=
  ⟨by rw [plucker, chart_rows, det_one]; exact one_ne_zero, (chart_schubert (Below.refl I) x).2⟩

@[expose] def readChart (I J : Pivot m N) (Y : Mat ℂ N m) (u : Free I J) : ℂ :=
  Y u.val.1 u.val.2

@[simp] theorem readChart_chart (I J : Pivot m N) (x : Free I J → ℂ) :
    readChart I J (chart I J x) = x := by
  funext u
  have hn : u.val.1 ≠ J.val u.val.2 := fun he => u.property.1 ⟨_, he.symm⟩
  simp only [readChart, chart, Matrix.of_apply, ite_eq_right hn, dite_eq_left u.property]
  rfl

theorem chart_injective (I J : Pivot m N) : Function.Injective (chart I J) :=
  Function.LeftInverse.injective (readChart_chart I J)

theorem chart_span_injective (I J : Pivot m N) :
    Function.Injective (fun x => spanCols (chart I J x)) := by
  intro x y h
  exact chart_injective _ _ (normalizedBasis_unique (chart_rows _ _ _) (chart_rows _ _ _) h)

theorem chart_eq_of_schubert (had : AdjacentChart I J) (he : Y.submatrix J.val id = 1)
    (h : InSchubert Y I) : chart I J (readChart I J Y) = Y := by
  have hs := supported_in_chart had he h.2
  ext i j
  by_cases hi : i ∈ Set.range J.val
  · obtain ⟨l,rfl⟩ := hi
    exact congrArg (fun A => A l j) ((chart_rows I J (readChart I J Y)).trans he.symm)
  · by_cases ht : i ≤ I.val j
    · have hn : i ≠ J.val j := fun h => hi ⟨_, h.symm⟩
      simp only [chart, Matrix.of_apply, ite_eq_right hn, dite_eq_left (And.intro hi ht), readChart]
    · exact (chart_supported had.1 _ i j (lt_of_not_ge ht)).trans (hs i j (lt_of_not_ge ht)).symm

theorem schubert_iff_chart (had : AdjacentChart I J) (he : Y.submatrix J.val id = 1) :
    InSchubert Y I ↔ ∃! x, chart I J x = Y := by
  constructor
  · intro h
    have ht := chart_eq_of_schubert had he h
    exact ⟨_,ht, fun x hx => chart_injective I J (hx.trans ht.symm)⟩
  · rintro ⟨x,rfl,_⟩
    exact chart_schubert had.1 x

theorem schubert_boundary (h : InSchubert Y I) :
    plucker Y I = 0 ↔ ∃ J, Precedes J I ∧ InSchubert Y J := by
  constructor
  · intro hi
    obtain ⟨K,hK, _⟩ := pivots_exists_unique h.1
    obtain ⟨J,hj,hkj⟩ := lower_predecessor (h.2 K hK.1) (by rintro rfl; exact hK.1 hi)
    exact ⟨J,hj,hK.inSchubert.mono hkj⟩
  · rintro ⟨J,hj,hY⟩
    by_contra hn
    have he := hj.1.antisymm (hY.2 I hn)
    have := hj.2
    rw [he] at this
    omega

theorem cover_coordinate (h : Precedes J I) :
    ∃ l, (J.val l).val + 1 = (I.val l).val ∧
      ∀ x, plucker (chart I J x) I = chart I J x (I.val l) l := by
  obtain ⟨l,hl,he⟩ := h.coordinate
  refine ⟨l,hl,fun x => ?_⟩
  have hr : Function.update J.val l (I.val l) = I.val := by
    funext j
    by_cases hj : j = l
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj, he _ hj]
  have hh := det_replace_pivot (chart_rows I J x) (I.val l) l
  rw [hr] at hh
  exact hh

end CriticalFeedback.Degree
