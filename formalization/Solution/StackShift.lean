module

public import Solution.StackEvaluate
public import Solution.StackSubst

/-! # Translation of each difference row by a single shift -/

public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation

variable {N m : ℕ} {q c ε : ℝ}

@[expose] def slot (b : Bool) (i : Fin N) : Fin (N+N) :=
  if b then Fin.castAdd N i else Fin.natAdd N i

theorem slot_surj (x : Fin (N+N)) : ∃ b i, x = slot b i := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  cases x with
  | inl i => exact ⟨true,i,rfl⟩
  | inr i => exact ⟨false,i,rfl⟩

theorem slot_val (b : Bool) (i : Fin N) :
    (slot b i).val = if b then i.val else N+i.val := by cases b <;> rfl

theorem slot_entry (H : Generators m) (b : Bool) (i : Fin N) (j : Fin m) :
    fullStack N q c ε H (slot b i) j = entry q c ε i.val (rowAt H b j) := by
  cases b
  · exact stack_bottom _ _ i j
  · exact stack_top _ _ i j

theorem slot_shift (A : Mat RF (N+N) m) (b : Bool) (i : Fin N) (j : Fin m) :
    (shiftBoth N * A) (slot b i) j =
      if h : i.val+1 < N then A (slot b ⟨i.val+1,h⟩) j else 0 := by
  rw [Matrix.mul_apply]
  have he (s : Fin (N+N)) :
      (shiftBoth N (slot b i) s ≠ 0) →
      ∃ h : i.val+1 < N, s = slot b ⟨i.val+1,h⟩ := by
    intro h
    simp only [shiftBoth,of_apply,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at h
    refine ⟨by rw [slot_val] at h;split at h <;> omega,Fin.ext ?_⟩
    rw [slot_val] at h
    simp only [slot_val]
    split_ifs at * <;> omega
  split_ifs with h
  · rw [sum_eq_single_of_mem _ (mem_univ (slot b ⟨i.val+1,h⟩))]
    · have hx : (slot b i).val+1 = (slot b ⟨i.val+1,h⟩).val ∧
          (slot b ⟨i.val+1,h⟩).val ≠ N := by
        simp only [slot_val];split <;> omega
      rw [shiftBoth,of_apply,ite_eq_left hx,one_mul]
    intro s _ hs
    exact mul_eq_zero_of_left (by_contra fun hn => hs (he s hn).choose_spec) _
  · exact sum_eq_zero fun s _ => mul_eq_zero_of_left
      (by_contra fun hn => h (he s hn).choose) _

theorem entry_step (q c ε : ℝ) (i : ℕ) (f : RPoly) :
    (X-C c) * entry q c ε (i+1) f + C ε * entry q c ε i f =
      C ε * (entry q c ε i f).comp (φ q c 1) := by
  rw [entry,entry,Function.iterate_succ_apply',pow_succ,map_mul,mul_comp,C_comp]
  linear_combination C (ε^i) * C ε * mul_diff q c ((diff q c)^[i] f)

theorem entry_shift (hq : q ≠ 0) (c ε : ℝ) (i : ℕ) (f : RPoly) :
    embed (entry q c ε (i+1) f) +
      algebraMap ℝ RF ε / embed (X-C c) * embed (entry q c ε i f) =
    algebraMap ℝ RF ε / embed (X-C c) * twist q c 1 (embed (entry q c ε i f)) := by
  rw [twist_embed hq]
  apply mul_left_cancel₀ (embed_ne_zero.mpr (monic_X_sub_C c).ne_zero)
  rw [mul_add,← mul_assoc _ (_ / _),← mul_assoc _ (_ / _),
    mul_div_cancel₀ _ (embed_ne_zero.mpr (monic_X_sub_C c).ne_zero)]
  simpa only [map_add,map_mul,embed_C] using congrArg embed (entry_step q c ε i f)

theorem stack_shift {H : Generators m} (hq : q ≠ 0) (c ε : ℝ)
    (hf : ∀ b j, (rowAt H b j).natDegree < N) :
    let Y := (fullStack N q c ε H).map embed
    (shiftBoth N + (algebraMap ℝ RF ε / embed (X-C c)) • (1 : Mat RF _ _)) * Y =
      (algebraMap ℝ RF ε / embed (X-C c)) • Y.map (twist q c 1) := by
  dsimp only
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
  apply Matrix.ext
  intro x j
  obtain ⟨b,i,rfl⟩ := slot_surj x
  simp only [Matrix.add_apply,slot_shift,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,slot_entry]
  have h := entry_shift hq c ε i.val (rowAt H b j)
  split_ifs with hi
  · simpa only [Matrix.map_apply,slot_entry] using h
  rw [entry_over q c ε _ ((hf b j).trans_le (by omega)),map_zero] at h
  exact h

end CriticalFeedback.Dilation
