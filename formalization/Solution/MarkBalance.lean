module

public import Solution.MarkRows

/-! # The displacement of complementary columns counts both steps of each correction -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation.Marks
variable {n j u : ℕ} {a : Marks n} {M : Mat RF n n}

@[expose] def chosen (a : Marks n) := univ.filter (fun i => a i = none)

theorem chosen_card (a : Marks n) : (chosen a).card = order a := card_filter _ _

theorem other_row {i : Fin n} (hi : a i ≠ none) (hn : (table M a).det ≠ 0) :
    ∃ k, ∀ y, table M a i y = (1 : Mat RF n n) k y := by
  simp only [table,of_apply]
  cases ha : a i with
  | none => exact (hi ha).elim
  | some m =>
    cases m with
    | none => exact ⟨i,fun _ => rfl⟩
    | some k =>
      have he : subdiags n 0 i k ≠ 0 := by
        intro hz
        exact hn (det_eq_zero_of_row_eq_zero i fun y => by simp only [table,of_apply,ha,entry,hz,zero_mul])
      refine ⟨k,fun y => ?_⟩
      rw [entry,subdiags,of_apply]
      rw [subdiags,of_apply] at he
      split_ifs at he ⊢ <;> simp_all only [ne_eq,not_true_eq_false,one_mul]

theorem balance_entry {i k : Fin n} (h : table M a i k ≠ 0) :
    (k.val:ℤ) - i.val + 2 * strict (a i) ≤ if a i = none then (k.val:ℤ) - i.val else 0 := by
  rw [table,of_apply] at h
  rcases ha : a i with _|(_|z)
  · simp [strict]
  · simp only [ha,entry,Matrix.one_apply] at h
    split_ifs at h with hi
    · simp [strict,hi]
    contradiction
  simp only [ha,entry,subdiags,of_apply,Matrix.one_apply] at h
  split_ifs at h with hi he <;> simp only [zero_mul,mul_zero,ne_eq,not_true_eq_false] at h
  · simp only [strict,reduceCtorEq,↓reduceIte]
    omega

theorem balance {σ : Equiv.Perm (Fin n)} (hσ : ∀ i, table M a i (σ i) ≠ 0)
    (hj : (chosen a).card = j) :
    let e := (chosen a).orderEmbOfFin hj
    ∑ i, ((e i).val:ℤ) + 2 * extra a ≤ ∑ i, ((σ (e i)).val:ℤ) := by
  intro e
  have h := sum_le_sum (s := univ) fun i _ => balance_entry (hσ i)
  rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp σ (fun i => (i.val:ℤ)),sub_self,zero_add,
    ← mul_sum,← Nat.cast_sum,← sum_filter] at h
  have he : ∑ i ∈ chosen a, (((σ i).val:ℤ) - i.val) =
      ∑ i, (((σ (e i)).val:ℤ) - (e i).val) := by
    have ht : univ.image e = chosen a := by
      apply Finset.coe_injective
      rw [coe_image,coe_univ,Set.image_univ]
      exact range_orderEmbOfFin _ _
    conv_lhs => rw [← ht,sum_image e.injective.injOn]
  unfold chosen at he
  rw [he,sum_sub_distrib] at h
  unfold extra
  linarith

theorem reduce {k : ℤ} {w : RF}
    (h : ∀ (I J : Fin j → Fin n), StrictMono I →
      (∑ i, ((I i).val:ℤ)) + 2*u ≤ ∑ i, ((J i).val:ℤ) →
        RGrade k (w * (M.submatrix I J).det)) :
    RGrade k (w * grouped M j u) := by
  rw [grouped,Finset.mul_sum]
  apply RGrade.sum
  intro a _
  split_ifs with hc
  · by_cases hn : (table M a).det = 0
    · rw [hn,mul_zero];exact RGrade.zero _
    let hj := (chosen_card a).trans hc.1
    let e := (chosen a).orderEmbOfFin hj
    have ht (i) (hi : ¬ ∃ s, e s = i) : a i ≠ none := by
      intro hz
      apply hi
      change i ∈ Set.range e
      rw [range_orderEmbOfFin]
      exact mem_filter.mpr ⟨mem_univ _,hz⟩
    obtain ⟨σ,hσ,he⟩ := complement_det _ e.injective (fun i hi => other_row (ht i hi) hn) hn
    have hb : (table M a).submatrix e (σ ∘ e) = M.submatrix e (σ ∘ e) := by
      ext i y
      simp only [submatrix_apply,table,of_apply,
        (mem_filter.mp ((chosen a).orderEmbOfFin_mem hj i)).2,entry,e]
    apply RGrade.perm σ
    rw [mul_left_comm,he,hb]
    exact h e _ e.strictMono (hc.2 ▸ balance hσ hj)
  rw [mul_zero];exact RGrade.zero _

theorem grouped_zero (M : Mat RF n n) (u : ℕ) :
    grouped M 0 u = if u = 0 then 1 else 0 := by
  rw [grouped,sum_eq_single_of_mem (fun _ => some none) (mem_univ _)]
  · have he : table M (fun _ => some none) = 1 := rfl
    simp [he,order,main,extra,strict,eq_comm]
  intro a _ ha
  split_ifs with h
  · by_contra hn
    obtain ⟨σ,hσ⟩ := Degree.nonzero_transversal (show (table M a)ᵀ.det ≠ 0 from
      (det_transpose _).trans_ne hn)
    have hc := balance (M := M) (a := a) (σ := σ) hσ ((chosen_card a).trans h.1)
    simp only [univ_eq_empty,sum_empty,zero_add] at hc
    have hj := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (main (a i)))).mp h.1
    have hu := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (strict (a i)))).mp
      (show extra a = 0 by omega)
    apply ha
    funext i
    have hv := hj i (mem_univ _)
    have hw := hu i (mem_univ _)
    rcases hm : a i with _|(_|_) <;> simp [hm,main,strict] at hv hw ⊢
  rfl

end CriticalFeedback.Dilation.Marks
