module

public import Solution.ShiftPivots

/-! # Normalized limiting frame with prefix pivots -/

public section
noncomputable section
open Finset Matrix
namespace CriticalFeedback.Dilation
open Degree
variable {N m : ℕ} {q c : ℝ} {Y : Mat RF (N+N) m} {i : ℕ}

@[expose] def prefixIndex (hm : m ≤ N) (i : ℕ) (j : Fin m) : Fin (N+N) :=
  ⟨if j.val < i then j.val else N + (j.val-i),by split <;> omega⟩

structure PrefixFrame (hm : m ≤ N) (q c : ℝ) (i : ℕ) (Y : Mat RF (N+N) m) : Prop where
  size : i ≤ m
  norm : Y.submatrix (prefixIndex hm i) id = 1
  supp : ∀ x j, prefixIndex hm i j < x → Y x j = 0
  shift : shiftInto q c Y

theorem prefix_exists (hm : m ≤ N) (hq : q ≠ 0) (hy : Frame Y) (hs : shiftInto q c Y)
    {w : Blade (N+N) m} (hw : represents w 1 Y) :
    ∃ (i : ℕ) (Z : Mat RF (N+N) m) (a : RPoly), PrefixFrame hm q c i Z ∧
      a ≠ 0 ∧ represents w a Z ∧ spanCols Y = spanCols Z := by
  obtain ⟨I,hI,hu,_⟩ := highest_pivot hy
  obtain ⟨i,hi,hij⟩ := pivot_cut I
  have hn : w I.val ≠ 0 := embed_ne_zero.mp (by rw [hw I.val,map_one,one_mul];exact hI)
  have he := hw.chart_span hn
  have hs' := shift_span hq hs he
  have ht := hw.chart_rows hn
  rw [← hw.chart hn] at hu
  have hi' : prefixIndex hm i = I.val := funext fun j => Fin.ext
    (pivot_rows hij (pivot_pred hq hu ht hs') j).symm
  refine ⟨i,inChart w I.val,w I.val,⟨hi,?_,?_,hs'⟩,hn,hw.normal hn,he.symm⟩
  · rwa [hi']
  · rw [hi'];exact hu

namespace PrefixFrame
variable {hm : m ≤ N} (h : PrefixFrame hm q c i Y)
include h

theorem pivot (k j : Fin m) : Y (prefixIndex hm i k) j = if k = j then 1 else 0 := by
  change Y.submatrix (prefixIndex hm i) id k j = _
  rw [h.norm,Matrix.one_apply]

theorem top (x : Fin N) (j : Fin m) (hx : x.val < i) :
    Y (slot true x) j = if x.val = j.val then 1 else 0 := by
  let k : Fin m := ⟨x.val,hx.trans_le h.size⟩
  have he : slot true x = prefixIndex hm i k := Fin.ext (by
    simp only [slot_val,prefixIndex,k,ite_eq_left hx];rfl)
  simp only [he,h.pivot,Fin.ext_iff]
  rfl

theorem pure (x : Fin N) (j : Fin m) (hj : j.val < i) (hx : i ≤ x.val) :
    Y (slot true x) j = 0 := by
  apply h.supp
  rw [Fin.lt_def,slot_val]
  simp only [prefixIndex,ite_eq_left hj,ite_true]
  omega

theorem bot (x : Fin N) (j : Fin m) :
    Y (slot false x) j = if i ≤ j.val ∧ x.val = j.val-i then 1 else 0 := by
  by_cases hl : i+x.val < m
  · let k : Fin m := ⟨i+x.val,hl⟩
    have he : slot false x = prefixIndex hm i k := Fin.ext (by
      simp [slot_val,prefixIndex,k])
    simp only [he,h.pivot,Fin.ext_iff]
    have : k.val = i+x.val := rfl
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right (by omega)]
  apply h.supp
  simp only [Fin.lt_def,slot_val,prefixIndex,Bool.false_eq_true,ite_false]
  split <;> omega

theorem bot_next (k j : Fin m) (hk : i ≤ k.val) :
    (shiftBoth N * Y) (prefixIndex hm i k) j =
      if k.val+1 = j.val then 1 else 0 := by
  let x : Fin N := ⟨k.val-i,by omega⟩
  have he : prefixIndex hm i k = slot false x := Fin.ext (by simp [slot_val,prefixIndex,hk,x])
  rw [he,slot_shift]
  have : x.val = k.val-i := rfl
  split_ifs
  · rw [h.bot,ite_eq_left (by dsimp;omega)]
  · rw [h.bot,ite_eq_right (by dsimp;omega)]
  · omega
  · rfl

end PrefixFrame
end CriticalFeedback.Dilation
