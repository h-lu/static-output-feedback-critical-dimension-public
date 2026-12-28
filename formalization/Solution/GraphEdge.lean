module

public import Solution.PrefixPivot

/-! # Determining the free corner from its first row -/

public section
noncomputable section
open Finset Matrix
namespace CriticalFeedback.Dilation

variable {N m : ℕ} {q c : ℝ} {Y : Mat RF (N+N) m} {i : ℕ}

theorem finite_height {α : Type} [Zero α] (u : ℕ → α) {n : ℕ} (hu : ∀ j ≥ n, u j = 0) :
    ∃ r ≤ n, (0 < r → u (r-1) ≠ 0) ∧ ∀ j ≥ r, u j = 0 := by
  classical
  let s := (range n).filter fun i => u i ≠ 0
  by_cases h : s.Nonempty
  · obtain ⟨k,hk,hmax⟩ := exists_max_image s id h
    obtain ⟨ht,hne⟩ := mem_filter.mp hk
    refine ⟨k+1,mem_range.mp ht,fun _ => hne,fun j hj => ?_⟩
    by_contra hn
    have hj' : j < n := lt_of_not_ge (fun hh => hn (hu j hh))
    exact (not_le.mpr hj) (hmax j (mem_filter.mpr ⟨mem_range.mpr hj',hn⟩))
  refine ⟨0,Nat.zero_le _,by simp,fun j _ => ?_⟩
  by_contra hn
  exact h ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun hh => hn (hu j hh)),hn⟩⟩

@[expose] def edge (hm : m ≤ N) (i : ℕ) (Y : Mat RF (N+N) m) (n : ℕ) : RF :=
  if h : n < m-i then Y (slot true ⟨i,by omega⟩) ⟨m-1-n,by omega⟩ else 0

theorem edge_end (hm : m ≤ N) (i : ℕ) (Y : Mat RF (N+N) m) :
    ∀ j ≥ m-i, edge hm i Y j = 0 := by
  intro j hj
  simp [edge,not_lt.mpr hj]

namespace PrefixFrame
variable {hm : m ≤ N} (h : PrefixFrame hm q c i Y)
include h

theorem next_sum (hq : q ≠ 0) {x : Fin N} (hx : i ≤ x.val) (j : Fin m) :
    (shiftBoth N * Y) (slot true x) j = ∑ k : Fin m,
      if i ≤ k.val ∧ k.val+1 = j.val then twist q c 1 (Y (slot true x) k) else 0 := by
  have ht := h.shift
  rw [shiftInto,twist_eq hq] at ht
  have he := congrFun (congrFun (image_coord ht h.norm) (slot true x)) j
  rw [he,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  simp only [Matrix.map_apply,submatrix_apply,id_eq,twist_eq hq]
  by_cases hk : i ≤ k.val
  · rw [h.bot_next k j hk]
    simp [hk,mul_ite]
  simp [h.pure _ _ (not_le.mp hk) hx,hk]

theorem corner (hq : q ≠ 0) (n : ℕ) (hn : i+n < N) (j : Fin m) (hj : i ≤ j.val) :
    Y (slot true ⟨i+n,hn⟩) j = twist q c n (edge hm i Y (n+(m-1-j.val))) := by
  induction n generalizing j with
  | zero =>
    rw [twist_zero hq,zero_add,edge,dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by dsimp;omega)
  | succ n ih =>
    let x : Fin N := ⟨i+n,by omega⟩
    have he := h.next_sum hq (x := x) (by simp [x]) j
    rw [slot_shift,dite_eq_left (show x.val+1 < N from hn)] at he
    refine he.trans ?_
    rw [← twist_succ hq]
    rcases hj.eq_or_lt with heq|hlt
    · rw [edge_end hm i Y _ (by omega),twist_eq hq,twist_eq hq,map_zero,map_zero]
      exact sum_eq_zero fun k _ => ite_eq_right (by omega)
    let k : Fin m := ⟨j.val-1,by omega⟩
    have hk : k.val = j.val-1 := rfl
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · rw [ite_eq_left (by omega),show Y (slot true x) k = _ from ih (by omega) k (by omega),
        show n+(m-1-k.val) = n+1+(m-1-j.val) by omega]
    exact fun l _ hl => ite_eq_right (by omega)

end PrefixFrame

end CriticalFeedback.Dilation
