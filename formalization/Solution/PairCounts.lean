module

public import Solution.ReducedForms
public import Support.Bounds

/-! # Equal-parity pairs in a Vandermonde product -/
public section
noncomputable section
open Finset
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ}

theorem count_ordered (s : Finset (Fin n)) :
    (∑ i ∈ s, (s.filter (fun j => i < j)).card) = s.card.choose 2 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have h : a ∉ s := fun he => lt_irrefl _ (ha _ he)
    have he : (insert a s).filter (fun j => a < j) = s := by
      rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem ha]
    have hf (i : Fin n) (hi : i ∈ s) : (insert a s).filter (fun j => i < j) =
        s.filter (fun j => i < j) := by
      rw [filter_insert,ite_eq_right (not_lt.mpr (ha _ hi).le)]
    rw [sum_insert h,he,card_insert_of_notMem h,Nat.choose_succ_succ,Nat.choose_one_right,
      ← ih]
    exact congrArg (s.card + ·) (sum_congr rfl fun i hi => congrArg card (hf i hi))

theorem count_class (p : Fin n → Prop) [DecidablePred p] :
    (∑ i, ∑ j ∈ Ioi i, if p i ∧ p j then 1 else 0) =
      (univ.filter p).card.choose 2 := by
  rw [← count_ordered,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i
  · simp only [hi,true_and,ite_true,← card_filter]
    congr 1
    ext j
    simp [and_comm]
  simp [hi]

@[expose] def multiplicity (a b : ℕ) : ℕ := if a%2 = b%2 then 1 else 0

theorem sum_multiplicities (a : Fin n → ℕ) :
    ∑ i, ∑ j ∈ Ioi i, multiplicity (a i) (a j) = sameParityPairs a univ := by
  rw [sameParityPairs,← count_class,← count_class,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold multiplicity
  split_ifs <;> omega

theorem pairs_image {k : ℕ} (a : Fin n → ℕ) (f : Fin k → Fin n) (hf : Function.Injective f) :
    sameParityPairs (a ∘ f) univ = sameParityPairs a (univ.image f) := by
  simp only [sameParityPairs,filter_image,Function.comp_apply,card_image_of_injective _ hf]

end CriticalFeedback.Dilation.Move

