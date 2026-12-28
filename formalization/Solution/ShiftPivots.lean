module

public import Solution.ResponseLimit

/-! # A highest pivot must be an initial segment in each list -/

public section
noncomputable section
open Finset Matrix
namespace CriticalFeedback.Dilation
open Degree

variable {N m : ℕ} {q c : ℝ} {Y : Mat RF (N+N) m} {I : Pivot m (N+N)}

theorem shift_row (Y : Mat RF (N+N) m) {x y : Fin (N+N)}
    (he : x.val+1 = y.val) (hn : y.val ≠ N) (j : Fin m) :
    (shiftBoth N * Y) x j = Y y j := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem _ (mem_univ y)]
  · rw [shiftBoth,of_apply,ite_eq_left ⟨he,hn⟩,one_mul]
  intro z _ hz
  rw [shiftBoth,of_apply,ite_eq_right (fun h => hz (Fin.ext (h.1.symm.trans he))),zero_mul]

theorem shift_below (hs : Supported I Y) (j : Fin m) (x : Fin (N+N))
    (h : (shiftBoth N * Y) x j ≠ 0) : x < I.val j := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero h
  have he : x.val+1 = y.val ∧ y.val ≠ N := by
    by_contra hn
    exact hy (by rw [shiftBoth,of_apply,ite_eq_right hn,zero_mul])
  exact lt_of_lt_of_le (show x < y by omega)
    (le_of_not_gt fun ht => right_ne_zero_of_mul hy (hs y j ht))

theorem pivot_pred (hq : q ≠ 0) (hs : Supported I Y) (hr : Y.submatrix I.val id = 1)
    (hh : shiftInto q c Y) (j : Fin m) (hp : 0 < (I.val j).val) (hn : (I.val j).val ≠ N) :
    ∃ k : Fin m, (I.val k).val+1 = (I.val j).val := by
  let x : Fin (N+N) := ⟨(I.val j).val-1,by omega⟩
  have hx : x.val+1 = (I.val j).val := by simp only [x];omega
  have he : (shiftBoth N * Y) x j ≠ 0 := by
    rw [shift_row Y hx hn]
    change Y.submatrix I.val id j j ≠ 0
    rw [hr,one_apply_eq]
    exact one_ne_zero
  rw [shiftInto,twist_eq hq] at hh
  have ht := congrFun (congrFun (image_coord hh hr) x) j
  rw [Matrix.mul_apply (M := Y.map _)] at ht
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (ht.symm.trans_ne he)
  have hb : x ≤ I.val k := le_of_not_gt fun h => left_ne_zero_of_mul hk
    (by rw [Matrix.map_apply,hs _ _ h,map_zero])
  have hc : I.val k < I.val j := shift_below hs _ _ (right_ne_zero_of_mul hk)
  exact ⟨k,by omega⟩

theorem pivot_cut (I : Pivot m (N+N)) :
    ∃ i ≤ m, ∀ j : Fin m, j.val < i ↔ (I.val j).val < N := by
  let s := univ.filter fun j => N ≤ (I.val j).val
  by_cases h : s.Nonempty
  · obtain ⟨t,ht,hh⟩ := exists_min_image s Fin.val h
    refine ⟨t.val,t.isLt.le,fun j => ⟨fun hj => ?_,fun hj => ?_⟩⟩
    · exact lt_of_not_ge fun hn => hj.not_ge (hh j (mem_filter.mpr ⟨mem_univ _,hn⟩))
    · have hv := (mem_filter.mp ht).2
      exact I.property.lt_iff_lt.mp (show I.val j < I.val t by omega)
  exact ⟨m,le_rfl,fun j => iff_of_true j.isLt (lt_of_not_ge fun hj =>
    h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)⟩

theorem consecutive {x y : Fin m} (h : (I.val x).val+1 = (I.val y).val) :
    x.val+1 = y.val := by
  have hxy : x < y := I.property.lt_iff_lt.mp (by omega)
  by_contra hn
  let z : Fin m := ⟨x.val+1,by omega⟩
  have hz : z.val = x.val+1 := rfl
  have := I.property (show x < z by omega)
  have := I.property (show z < y by omega)
  omega

theorem pivot_rows {i : ℕ} (hi : ∀ j : Fin m, j.val < i ↔ (I.val j).val < N)
    (hp : ∀ j : Fin m, 0 < (I.val j).val → (I.val j).val ≠ N →
      ∃ k, (I.val k).val+1 = (I.val j).val) (j : Fin m) :
    (I.val j).val = if j.val < i then j.val else N + (j.val-i) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj := hi j
    by_cases hz : (I.val j).val = 0
    · have := pivot_lower I j
      split <;> omega
    by_cases hn : (I.val j).val = N
    · have h : j.val ≤ i := by
        by_contra! h
        let k : Fin m := ⟨i,by omega⟩
        have hk := hi k
        have := I.property (show k < j from h)
        have : k.val = i := rfl
        omega
      split <;> omega
    obtain ⟨k,hk⟩ := hp j (Nat.pos_of_ne_zero hz) hn
    have hs := consecutive (I := I) hk
    have he := ih k (by omega)
    have := hi k
    split_ifs at * <;> omega

end CriticalFeedback.Dilation
