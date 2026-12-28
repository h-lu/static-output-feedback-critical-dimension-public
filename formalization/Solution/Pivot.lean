module

public import Solution.Minors

/-!
# Increasing row sets and the covering relation

Comparisons in the componentwise order reduce to cardinalities of
initial intervals. A cover changes one coordinate by one. The same
proof of the chart dimension applies on both sides of a cover.
-/

public section
noncomputable section
open Matrix Finset
open scoped Classical

namespace CriticalFeedback.Degree

variable {m N : ℕ} {I J K : Pivot m N}

theorem initial_segment_le {a : Fin m} {b : Fin N} {f : Fin m → Fin N}
    (hf : Function.Injective f) (h : ∀ j ≤ a, f j ≤ b) : a.val ≤ b.val := by
  have he := card_le_card_of_injOn (s := Iic a) (t := Iic b) f
    (fun j hj => mem_Iic.mpr (h j (mem_Iic.mp hj))) hf.injOn
  rw [Fin.card_Iic, Fin.card_Iic] at he
  omega

theorem pivot_lower (I : Pivot m N) (j : Fin m) : j.val ≤ (I.val j).val :=
  initial_segment_le I.property.injective (fun _ h => I.property.monotone h)

theorem pivot_upper (I : Pivot m N) (j : Fin m) : (I.val j).val + m ≤ N + j.val := by
  have he := card_le_card_of_injOn (s := Ici j) (t := Ici (I.val j)) I.val
    (fun _ h => mem_Ici.mpr (I.property.monotone (mem_Ici.mp h))) I.property.injective.injOn
  rw [Fin.card_Ici, Fin.card_Ici] at he
  omega

theorem exists_large_index (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    ∃ i, i ≤ j ∧ j ≤ σ i := by
  by_contra! h
  have he := card_le_card_of_injOn (s := Iic j) (t := Iio j) σ
    (fun i hi => mem_Iio.mpr (h i (mem_Iic.mp hi))) σ.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at he
  omega

theorem Below.refl (I : Pivot m N) : Below I I := fun _ => le_rfl

theorem Below.trans (h : Below I J) (h' : Below J K) : Below I K :=
  fun j => (h j).trans (h' j)

theorem Below.antisymm (h : Below I J) (h' : Below J I) : I = J :=
  Subtype.ext (funext fun i => le_antisymm (h i) (h' i))

theorem Below.strict_some (h : Below J I) (hne : J ≠ I) : ∃ i, J.val i < I.val i := by
  by_contra! he
  exact hne (h.antisymm he)

theorem weight_add (I : Pivot m N) :
    weight I + ∑ h : Fin m, h.val = ∑ h, (I.val h).val := by
  rw [weight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ => Nat.sub_add_cancel (pivot_lower I h)

theorem Below.weight_le (h : Below J I) : weight J ≤ weight I := by
  have hle : (∑ i, (J.val i).val) ≤ ∑ i, (I.val i).val :=
    Finset.sum_le_sum fun i _ => h i
  rw [← weight_add J, ← weight_add I] at hle
  exact Nat.le_of_add_le_add_right hle

theorem Below.weight_lt (h : Below J I) (hne : J ≠ I) : weight J < weight I := by
  obtain ⟨i, hi⟩ := h.strict_some hne
  have hlt : (∑ j, (J.val j).val) < ∑ j, (I.val j).val :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, hi⟩
  rw [← weight_add J, ← weight_add I] at hlt
  exact Nat.lt_of_add_lt_add_right hlt

theorem Below.eq_of_weight_le (h : Below J I) (hw : weight I ≤ weight J) : J = I :=
  by_contradiction fun hn => (h.weight_lt hn).not_ge hw

theorem weight_zero_iff (I : Pivot m N) :
    weight I = 0 ↔ ∀ i, (I.val i).val = i.val := by
  rw [weight, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · exact fun h i => Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp (h i (mem_univ _))) (pivot_lower I i)
  · exact fun h i _ => Nat.sub_eq_zero_iff_le.mpr (h i).le

theorem weight_zero_unique (hi : weight I = 0) (hj : weight J = 0) : I = J :=
  Subtype.ext (funext fun i => Fin.ext (((weight_zero_iff I).mp hi i).trans
    ((weight_zero_iff J).mp hj i).symm))

theorem coordinate_weight {i : Fin m} (h : ∀ j, j ≠ i → J.val j = I.val j)
    (hi : (J.val i).val + 1 = (I.val i).val) : weight J + 1 = weight I := by
  have hsum : (∑ j ∈ univ.erase i, (J.val j).val) =
      ∑ j ∈ univ.erase i, (I.val j).val :=
    sum_congr rfl fun j hj => congrArg Fin.val (h j (mem_erase.mp hj).1)
  have ha := weight_add I
  have hb := weight_add J
  rw [← sum_erase_add _ (fun j => (I.val j).val) (mem_univ i)] at ha
  rw [← sum_erase_add _ (fun j => (J.val j).val) (mem_univ i), hsum] at hb
  omega

theorem Precedes.coordinate (h : Precedes J I) :
    ∃ i, (J.val i).val + 1 = (I.val i).val ∧ ∀ j, j ≠ i → J.val j = I.val j := by
  obtain ⟨hle, hw⟩ := h
  obtain ⟨i, hi⟩ := hle.strict_some (by rintro rfl; omega)
  have ha := weight_add I
  have hb := weight_add J
  rw [← sum_erase_add _ (fun j => (I.val j).val) (mem_univ i)] at ha
  rw [← sum_erase_add _ (fun j => (J.val j).val) (mem_univ i)] at hb
  have hc : ∀ j ∈ univ.erase i, (J.val j).val ≤ (I.val j).val := fun j _ => hle j
  have hd := Finset.sum_le_sum hc
  refine ⟨i, by omega, fun j hj => Fin.ext ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le hc).mp (by omega) _ (mem_erase.mpr ⟨hj, mem_univ _⟩)

theorem lower_predecessor (h : Below K I) (hne : K ≠ I) :
    ∃ J, Precedes J I ∧ Below K J := by
  let s := univ.filter fun j => K.val j < I.val j
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := h.strict_some hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := s.min' hs
  have hi : K.val i < I.val i := (mem_filter.mp (s.min'_mem hs)).2
  let r : Fin N := ⟨(I.val i).val-1, by omega⟩
  have hr : r.val + 1 = (I.val i).val := by dsimp [r]; omega
  have hl : K.val i ≤ r := by omega
  have hm : StrictMono (Function.update I.val i r) := by
    intro a b hab
    by_cases hb : b = i
    · subst b
      rw [Function.update_self, Function.update_of_ne hab.ne]
      have he : I.val a = K.val a := by
        refine le_antisymm (le_of_not_gt ?_) (h a)
        intro ha
        exact hab.not_ge (s.min'_le a (mem_filter.mpr ⟨mem_univ _, ha⟩))
      rw [he]
      exact (K.property hab).trans_le hl
    · rw [Function.update_of_ne hb]
      by_cases ha : a = i
      · subst a
        rw [Function.update_self]
        exact lt_trans (by omega : r < I.val i) (I.property hab)
      · rw [Function.update_of_ne ha]
        exact I.property hab
  let J : Pivot m N := ⟨_, hm⟩
  have hj : J.val i = r := Function.update_self _ _ _
  have hj' : ∀ j, j ≠ i → J.val j = I.val j := fun j h => Function.update_of_ne h _ _
  refine ⟨J, ⟨?_, coordinate_weight hj' (by rw [hj]; exact hr)⟩, ?_⟩
  · intro j
    by_cases he : j = i
    · rw [he, hj]; omega
    · rw [hj' j he]
  · intro j
    by_cases he : j = i
    · rw [he, hj]; exact hl
    · rw [hj' j he]; exact h _

/-- The occupied rows higher than a chart threshold are unchanged
when passing across one cover. -/
@[expose] def AdjacentChart (I J : Pivot m N) : Prop :=
  Below J I ∧ ∀ h j, h < j → I.val h < J.val j

theorem adjacent_self (I : Pivot m N) : AdjacentChart I I :=
  ⟨Below.refl _, fun _ _ h => I.property h⟩

theorem Precedes.adjacent (h : Precedes J I) : AdjacentChart I J := by
  obtain ⟨l, _, he⟩ := h.coordinate
  refine ⟨h.1, fun i j hij => ?_⟩
  by_cases hj : j = l
  · rw [← he i (by omega)]
    exact J.property hij
  · rw [he j hj]
    exact I.property hij

theorem card_free (h : AdjacentChart I J) : Fintype.card (Free I J) = weight I := by
  let e : Free I J ≃ Σ j : Fin m, {i : Fin N // i ∉ Set.range J.val ∧ i ≤ I.val j} :=
    { toFun := fun x => ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
      invFun := fun x => ⟨(x.2.val,x.1),x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, weight]
  apply sum_congr rfl
  intro j _
  rw [Fintype.card_subtype]
  have hs : (Iic j).image J.val ⊆ Iic (I.val j) := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    exact mem_Iic.mpr ((J.property.monotone (mem_Iic.mp hl)).trans (h.1 j))
  have he : univ.filter (fun i => i ∉ Set.range J.val ∧ i ≤ I.val j) =
      Iic (I.val j) \ (Iic j).image J.val := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_Iic, mem_image]
    refine ⟨fun ⟨hn,hi⟩ => ⟨hi, fun ⟨l,_,hl⟩ => hn ⟨l,hl⟩⟩, ?_⟩
    rintro ⟨hi,hm⟩
    refine ⟨?_,hi⟩
    rintro ⟨l,rfl⟩
    exact hm ⟨l, le_of_not_gt (fun hlt => hi.not_gt (h.2 j l hlt)), rfl⟩
  rw [he, card_sdiff_of_subset hs, card_image_of_injective _ J.property.injective,
    Fin.card_Iic, Fin.card_Iic]
  omega

end CriticalFeedback.Degree
