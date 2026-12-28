module

public import Solution.ReorderPlane

/-! # The pure directions and the remaining graph at reflection -/

public section
noncomputable section
open Matrix
namespace CriticalFeedback.Dilation
open Degree

variable {s i r : ℕ} {U Z : TwinFrame s}

theorem mixed_prefix (hu : Frame U) (h : spanCols (mixedShift U) ≤ spanCols (U.map flipRat)) :
    ∃ i Z, PrefixFrame le_rfl (-1) 0 i Z ∧ spanCols U = spanCols (unpack Z) := by
  obtain ⟨I,hI,hs,_⟩ := highest_pivot (repack_frame hu)
  let V := normalizedBasis (repack U) I.val
  let hn := normalizedBasis_rows hI
  have hshift := shift_span (by norm_num : (-1:ℝ) ≠ 0) (mixed_inclusion h)
    (normalizedBasis_span hI)
  obtain ⟨i,hi,hij⟩ := pivot_cut I
  have he : prefixIndex le_rfl i = I.val := funext fun j => Fin.ext
    (pivot_rows hij (pivot_pred (by norm_num : (-1:ℝ) ≠ 0) hs hn hshift) j).symm
  refine ⟨i,V,⟨hi,by rw [he];exact hn,by rw [he];exact hs,hshift⟩,?_⟩
  unfold V normalizedBasis
  rw [unpack_mul,unpack_pack,spanCols_mul _ (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hI)).ne_zero]

theorem perm_cols {N m : ℕ} (Y : Mat RF N m) (σ : Equiv.Perm (Fin m)) :
    spanCols (Y.submatrix id σ) = spanCols Y := by
  have he : Y * selection RF σ = Y.submatrix id σ := by
    rw [selection,← submatrix_id_id Y,← submatrix_mul _ _ id id σ Function.bijective_id,
      Matrix.mul_one,submatrix_id_id]
  rw [← he]
  exact spanCols_mul Y (frame_iff_det.mp (selection_frame σ.injective))

theorem unpack_upper (h : PrefixFrame le_rfl (-1) 0 i Z) (x y : Fin s) :
    unpack Z (slot true x) (revFrom i y) =
      if i ≤ y.val ∧ x = y then 1 else 0 := by
  rw [unpack,stack_slot,ite_eq_left (rfl : true = true),submatrix_apply]
  change Z (slot false x.rev) (revFrom i y) = _
  rw [h.bot,revFrom_val,Fin.val_rev]
  split_ifs <;> first | rfl | omega

theorem unpack_lower (h : PrefixFrame le_rfl (-1) 0 i Z)
    (hend : ∀ j ≥ r, edge le_rfl i Z j = 0) (x y : Fin s) :
    unpack Z (slot false x) (revFrom i y) =
      if y.val < i then (if x = y then 1 else 0)
      else if i ≤ x.val then anti r (edge le_rfl i Z) (-1) 0 (x.val-i) (y.val-i)
      else 0 := by
  rw [unpack,stack_slot,ite_eq_right (by decide : ¬ false = true)]
  change Z (slot true x) (revFrom i y) = _
  by_cases hy : y.val < i
  · rw [ite_eq_left hy,show revFrom i y = y by apply Fin.ext;rw [revFrom_val,ite_eq_left hy]]
    rcases lt_or_ge x.val i with hx|hx
    · rw [h.top _ _ hx];simp [Fin.ext_iff]
    rw [h.pure x y hy hx,ite_eq_right (by omega)]
  rw [ite_eq_right hy]
  have he : (revFrom i y).val = s-1-(y.val-i) := by rw [revFrom_val,ite_eq_right hy]
  rcases lt_or_ge x.val i with hx|hx
  · rw [h.top _ _ hx,ite_eq_right (by omega),ite_eq_right (by omega)]
  have ht := h.corner (by norm_num : (-1:ℝ) ≠ 0) (x.val-i) (by omega) (revFrom i y) (by omega)
  rw [show (⟨i+(x.val-i),by omega⟩ : Fin s) = x from Fin.ext (by dsimp;omega),
    show s-1-(revFrom i y).val = y.val-i by omega] at ht
  rw [ht,ite_eq_left hx,anti]
  split_ifs with hn
  · rfl
  rw [hend _ (by omega),twist_eq (by norm_num : (-1:ℝ) ≠ 0),map_zero]

theorem mixed_middle (hu : Frame U) (h : spanCols (mixedShift U) ≤ spanCols (U.map flipRat)) :
    ∃ (l : Block) (b : ℕ → RF), l.i + l.r + l.k = s ∧ (0 < l.r → b (l.r-1) ≠ 0) ∧
      spanCols U = spanCols (middle s l b) := by
  obtain ⟨i,Z,hz,he⟩ := mixed_prefix hu h
  obtain ⟨r,hr,hb,hend⟩ := finite_height _ (edge_end le_rfl i Z)
  let l : Block := ⟨i,s-i-r,r⟩
  have hm : middle s l (edge le_rfl i Z) =
      (unpack Z).submatrix id (revPermFrom s i) := by
    apply Matrix.ext
    intro x y
    obtain ⟨a,x,rfl⟩ := slot_surj x
    rw [middle,stack_slot]
    cases a
    · exact (unpack_lower hz hend x y).symm
    exact (unpack_upper hz x y).symm
  exact ⟨l,_,by have := hz.size;unfold l;dsimp;omega,hb,by rw [hm,perm_cols,he]⟩

end CriticalFeedback.Dilation
