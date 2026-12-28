module

public import Solution.Chains

/-!
# The determinantal chain count

Decreasing one row index multiplies its entry in column j by the
difference of the two indices. The sum of these differences is the
weight for every permutation in the determinant. Illegal decrements
produce either a zero row or two equal rows.
-/

public section
noncomputable section
open Matrix Finset
open scoped Classical

namespace CriticalFeedback.Degree
variable {m N : ℕ} {I J : Pivot m N}

@[expose] def factorialEntry (i j : ℕ) : ℚ :=
  if j ≤ i then 1 / (Nat.factorial (i-j) : ℚ) else 0

theorem factorialEntry_succ (i j : ℕ) :
    ((i+1 : ℕ) - (j : ℚ)) * factorialEntry (i+1) j = factorialEntry i j := by
  by_cases hj : j ≤ i
  · rw [← Nat.cast_sub (by omega : j ≤ i+1), factorialEntry, factorialEntry,
      ite_eq_left (by omega : j ≤ i+1), ite_eq_left hj,
      show i+1-j = (i-j)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hn : (((i-j)+1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [← mul_div_assoc, mul_div_mul_left _ _ hn]
  · by_cases he : j = i+1
    · subst j
      simp [factorialEntry]
    · simp [factorialEntry,hj,show ¬j ≤ i+1 by omega]

theorem factorialEntry_zero (j : ℕ) : ((0 : ℚ) - j) * factorialEntry 0 j = 0 := by
  cases j <;> simp [factorialEntry]

@[expose] def decrement (I : Pivot m N) (l : Fin m) : Mat ℚ m m :=
  Matrix.of fun h j =>
    (if h = l then ((I.val h).val : ℚ) - j.val else 1) * factorialMatrix I h j

theorem decrement_term (I : Pivot m N) (l : Fin m) (σ : Equiv.Perm (Fin m)) :
    (∏ i, (decrement I l)ᵀ (σ i) i) =
      (((I.val l).val : ℚ) - (σ l).val) * ∏ i, (factorialMatrix I)ᵀ (σ i) i := by
  simp only [decrement, Matrix.transpose_apply, Matrix.of_apply, prod_mul_distrib,
    Finset.prod_ite_eq', mem_univ, ite_true]

theorem weight_diff (I : Pivot m N) (σ : Equiv.Perm (Fin m)) :
    (∑ i, (((I.val i).val : ℚ) - (σ i).val)) = weight I := by
  rw [sum_sub_distrib, Equiv.sum_comp σ (fun j => (j.val : ℚ))]
  have h := congrArg (fun a : ℕ => (a : ℚ)) (weight_add I)
  push_cast at h
  exact sub_eq_iff_eq_add.mpr h.symm

theorem decrement_sum (I : Pivot m N) :
    (∑ l, (decrement I l).det) = (weight I : ℚ) * (factorialMatrix I).det := by
  rw [← det_transpose (factorialMatrix I)]
  simp_rw [← det_transpose (decrement I _), det_apply', decrement_term]
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, weight_diff, mul_left_comm]

theorem decrement_entry (I : Pivot m N) (l : Fin m) {r : ℕ}
    (hr : (I.val l).val = r+1) (j : Fin m) :
    decrement I l l j = factorialEntry r j.val := by
  change (if l = l then ((I.val l).val : ℚ) - j.val else 1) *
    factorialEntry (I.val l).val j.val = _
  rw [ite_eq_left rfl, hr, factorialEntry_succ]

theorem decrement_other (I : Pivot m N) {l h : Fin m} (hn : h ≠ l) (j : Fin m) :
    decrement I l h j = factorialEntry (I.val h).val j.val := by
  simp only [decrement, Matrix.of_apply, ite_eq_right hn, one_mul]
  rfl

theorem decrement_predecessor (h : Precedes J I) {l : Fin m}
    (hl : J.val l ≠ I.val l) : decrement I l = factorialMatrix J := by
  obtain ⟨i, hi, he⟩ := h.coordinate
  have hli : l = i := by_contradiction fun hn => hl (he l hn)
  subst i
  ext a j
  by_cases ha : a = l
  · subst a
    exact decrement_entry I l hi.symm j
  · rw [decrement_other _ ha, ← he a ha]
    rfl

theorem legal_of_nonzero (I : Pivot m N) (l : Fin m) (h : (decrement I l).det ≠ 0) :
    ∃ J : Preds I, J.val.val l ≠ I.val l := by
  have hpos : (I.val l).val ≠ 0 := by
    intro hz
    apply h
    refine det_eq_zero_of_row_eq_zero l (fun j => ?_)
    change (if l = l then ((I.val l).val : ℚ) - j.val else 1) *
      factorialEntry (I.val l).val j.val = 0
    rw [ite_eq_left rfl, hz, Nat.cast_zero, factorialEntry_zero]
  let r : Fin N := ⟨(I.val l).val - 1, by omega⟩
  have hr : (I.val l).val = r.val + 1 := by dsimp [r]; omega
  have hi : ∀ j, j < l → I.val j < r := by
    intro j hj
    have hj' := I.property hj
    by_contra hn
    have he : (I.val j).val = r.val := by omega
    apply h
    apply det_zero_of_row_eq hj.ne
    funext b
    rw [decrement_other _ hj.ne, decrement_entry _ _ hr, he]
  have hs : StrictMono (Function.update I.val l r) := by
    intro a b hab
    by_cases hb : b = l
    · subst b
      rw [Function.update_of_ne hab.ne, Function.update_self]
      exact hi a hab
    · rw [Function.update_of_ne hb]
      by_cases ha : a = l
      · subst a
        rw [Function.update_self]
        exact lt_trans (by omega : r < I.val l) (I.property hab)
      · rw [Function.update_of_ne ha]
        exact I.property hab
  let J : Pivot m N := ⟨_,hs⟩
  have hj : J.val l = r := Function.update_self _ _ _
  have he (j : Fin m) (h : j ≠ l) : J.val j = I.val j := Function.update_of_ne h _ _
  have hp : Precedes J I := by
    refine ⟨fun j => ?_, coordinate_weight he (by rw [hj,hr])⟩
    by_cases h : j = l
    · rw [h,hj]; omega
    · rw [he j h]
  exact ⟨⟨J,hp⟩,show J.val l ≠ I.val l by rw [hj]; omega⟩

theorem pred_unique_at {J K : Preds I} {l : Fin m}
    (hj : J.val.val l ≠ I.val l) (hk : K.val.val l ≠ I.val l) : J = K := by
  obtain ⟨a,ha,he⟩ := J.property.coordinate
  obtain ⟨b,hb,he'⟩ := K.property.coordinate
  have h₁ : l = a := by_contradiction (fun hn => hj (he l hn))
  have h₂ : l = b := by_contradiction (fun hn => hk (he' l hn))
  subst a b
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i = l
  · rw [hi]; exact Fin.ext (by omega)
  · rw [he i hi, he' i hi]

theorem predecessor_sum (I : Pivot m N) :
    (∑ J : Preds I, (factorialMatrix J.val).det) = (weight I : ℚ) * (factorialMatrix I).det := by
  let f := fun (J : Preds I) (l : Fin m) =>
    if J.val.val l ≠ I.val l then (factorialMatrix J.val).det else 0
  calc
    _ = ∑ J, ∑ l, f J l := by
      refine sum_congr rfl fun J _ => ?_
      obtain ⟨l, hl, he⟩ := J.property.coordinate
      have hn : J.val.val l ≠ I.val l := by omega
      rw [sum_eq_single l]
      · exact (ite_eq_left hn).symm
      · intro b _ hb
        simp [f, he b hb]
      · simp
    _ = ∑ l, (decrement I l).det := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      by_cases hs : ∃ J : Preds I, J.val.val l ≠ I.val l
      · obtain ⟨J,hj⟩ := hs
        rw [sum_eq_single J, decrement_predecessor J.property hj]
        · exact ite_eq_left hj
        · intro K _ hk
          exact ite_eq_right (fun h => hk (pred_unique_at h hj))
        · simp
      · have hd : (decrement I l).det = 0 := by_contradiction fun hn => hs (legal_of_nonzero _ _ hn)
        rw [hd]
        exact sum_eq_zero fun J _ => ite_eq_right (fun h => hs ⟨J,h⟩)
    _ = _ := decrement_sum _

theorem factorial_det_zero (h : weight I = 0) : (factorialMatrix I).det = 1 := by
  have he := (weight_zero_iff I).mp h
  have ht : (factorialMatrix I).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [factorialMatrix, he, hij.not_ge]
  rw [det_of_isLowerTriangular _ ht]
  simp [factorialMatrix, he]

theorem chains_factorial (I : Pivot m N) :
    (chains I : ℚ) = (weight I).factorial * (factorialMatrix I).det := by
  induction I using WellFounded.induction (measure (fun I : Pivot m N => weight I)).wf with
  | h I ih =>
    by_cases hw : weight I = 0
    · rw [chains_zero hw, factorial_det_zero hw, hw, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hpos : 0 < weight I := Nat.pos_of_ne_zero hw
    rw [chains_step hpos, sum_preds, Nat.cast_sum]
    calc
      _ = ∑ J : Preds I, (((weight I - 1).factorial : ℕ) : ℚ) * (factorialMatrix J.val).det := by
        refine sum_congr rfl fun J _ => ?_
        have hJ := J.property.2
        rw [ih J.val (show weight J.val < weight I by omega),
          show weight I - 1 = weight J.val by omega]
      _ = _ := by
        rw [← Finset.mul_sum, predecessor_sum, ← mul_assoc]
        have hfac : (weight I).factorial = (weight I - 1).factorial * weight I := by
          have ht := Nat.factorial_succ (weight I - 1)
          rw [Nat.sub_add_cancel hpos, Nat.mul_comm] at ht
          exact ht
        rw [hfac, Nat.cast_mul]

end CriticalFeedback.Degree
