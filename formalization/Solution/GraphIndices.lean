module

public import Solution.MinorTools
public import Solution.HankelShift

/-! # Replacing second-list positions by rows of the Hankel corner -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation

variable {d : Size} {l : Block} {j : ℕ}

theorem Block.ok.bounds (h : l.ok d) :
    l.i ≤ d.m ∧ l.r ≤ d.m-l.i ∧ l.i+l.r ≤ d.N := by
  have := d.room
  unfold Block.ok at h
  omega

@[expose] def replaced (h : l.ok d) (J : Fin j → Fin l.r) (s : Fin j) : Fin d.m :=
  ⟨d.m-1-(J s).val,by have := h.bounds;omega⟩

theorem replaced_inj (hl : l.ok d) {J : Fin j → Fin l.r} (hj : StrictMono J) :
    Function.Injective (replaced hl J) := by
  intro s t he
  apply hj.injective
  have e := congrArg Fin.val he
  have := hl.bounds
  simp only [replaced] at e
  omega

@[expose] def prefixOrder (d : Size) (l : Block) (y : Fin d.m) : Fin d.N :=
  ⟨if y.val < l.i then y.val else y.val-l.i,by have := d.room;split <;> omega⟩

theorem slot_prefix (d : Size) (l : Block) (y : Fin d.m) :
    slot (initial l.i y) (prefixOrder d l y) = prefixIndex d.room l.i y := by
  apply Fin.ext
  simp [slot_val,initial,prefixOrder,prefixIndex]
  split <;> simp_all

theorem prefix_order_sum (hl : l.ok d) :
    ∑ y : Fin d.m, (prefixOrder d l y).val = ν l.i (d.m-l.i) := by
  have hm : l.i+(d.m-l.i)=d.m := by have := hl.bounds;omega
  have he (y : Fin d.m) : (prefixOrder d l y).val =
      catIndices (Fin.val : Fin l.i → ℕ) (Fin.val : Fin (d.m-l.i) → ℕ) y := by
    by_cases h : y.val < l.i
    · simp [prefixOrder,catIndices,h]
    simp [prefixOrder,catIndices,h,show y.val-l.i < d.m-l.i by omega]
  simp only [he,cat_sum _ _ hm,sum_fin_val,ν]

@[expose] def minorList (hl : l.ok d) (J : Fin j → Fin l.r) : Fin d.m → Bool :=
  Function.extend (replaced hl J) (fun _ => true) (initial l.i)

@[expose] def minorOrder (hl : l.ok d) (I J : Fin j → Fin l.r) : Fin d.m → Fin d.N :=
  Function.extend (replaced hl J) (fun s => ⟨l.i+(I s).val,by have := hl.bounds;omega⟩)
    (prefixOrder d l)

theorem replacement_size (hl : l.ok d) {J : Fin j → Fin l.r} (hj : StrictMono J) :
    (front (minorList hl J)).card = l.i+j ∧
      (back (minorList hl J)).card = (d.m-l.i)-j := by
  have he := replaced_inj hl hj
  have hi : (front (initial (m := d.m) l.i)).card = l.i :=
    initial_card (l := d.m-l.i) (by have := hl.bounds;omega)
  have hc : (front (minorList hl J)).card = l.i+j := by
    have h := sum_changed (fun i => if minorList hl J i then 1 else 0 : Fin d.m → ℕ)
      (fun i => if initial l.i i then 1 else 0) he (fun i hn => by
        rw [minorList,Function.extend_apply' _ _ _ hn])
    have ht (s) : initial l.i (replaced hl J s) = false := by
      have := hl.bounds
      simp [initial,replaced]
      exact decide_eq_false (by omega)
    simp only [ht,minorList,he.extend_apply,Bool.false_eq_true,ite_false,ite_true,
      sum_const_zero,add_zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    rw [front,card_filter] at hi ⊢
    exact h.trans (by rw [hi])
  have ht := sizes (minorList hl J)
  rw [hc,Fintype.card_fin] at ht
  exact ⟨hc,by omega⟩

end CriticalFeedback.Dilation
