module

public import Solution.Pivot

/-!
# Counting chains by the last step

We first keep the path length independent of the end point. Deleting
the final point gives an actual equivalence with the disjoint union over
predecessors. We then specialize to the weight and the frozen set count.
-/

public section
noncomputable section
open Finset
open scoped Classical

namespace CriticalFeedback.Degree
variable {m N : ℕ}

abbrev Paths (k : ℕ) (I : Pivot m N) :=
  {c : Fin (k+1) → Pivot m N //
    weight (c 0) = 0 ∧ c (Fin.last k) = I ∧
    ∀ j : Fin k, Precedes (c j.castSucc) (c j.succ)}

abbrev Preds (I : Pivot m N) := {J // Precedes J I}

theorem sum_preds {M : Type} [AddCommMonoid M] (I : Pivot m N) (f : Pivot m N → M) :
    ∑ J, (if Precedes J I then f J else 0) = ∑ J : Preds I, f J.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem chains_eq (I : Pivot m N) : chains I = Fintype.card (Paths (weight I) I) := by
  rw [chains, Set.ncard_ofPred, Nat.card_eq_fintype_card]

@[expose] def splitPath (k : ℕ) (I : Pivot m N) :
    Paths (k+1) I ≃ Σ J : Preds I, Paths k J.val where
  toFun c := by
    let d : Fin (k+1) → Pivot m N := fun j => c.val j.castSucc
    have hl : Precedes (d (Fin.last k)) I := by
      have h := c.property.2.2 (Fin.last k)
      rw [Fin.succ_last, c.property.2.1] at h
      exact h
    refine ⟨⟨_,hl⟩, d, c.property.1, rfl, fun j => ?_⟩
    have h := c.property.2.2 j.castSucc
    rw [← Fin.castSucc_succ] at h
    exact h
  invFun u := by
    let d : Fin (k+2) → Pivot m N := Fin.snoc u.2.val I
    refine ⟨d, ?_, Fin.snoc_last _ _, fun j => ?_⟩
    · change weight (Fin.snoc (α := fun _ => Pivot m N) u.2.val I (0 : Fin (k+1)).castSucc) = 0
      rw [Fin.snoc_castSucc]
      exact u.2.property.1
    · induction j using Fin.lastCases with
      | last =>
        simp only [d, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, u.2.property.2.1]
        exact u.1.property
      | cast j =>
        simp only [d, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact u.2.property.2.2 j
  left_inv c := by
    apply Subtype.ext
    change Fin.snoc (α := fun _ => Pivot m N) (Fin.init c.val) I = c.val
    exact (congrArg (Fin.snoc (α := fun _ => Pivot m N) (Fin.init c.val)) c.property.2.1.symm).trans
      (Fin.snoc_init_self c.val)
  right_inv u := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      change Fin.snoc (α := fun _ => Pivot m N) u.2.val I (Fin.last k).castSucc = u.1.val
      rw [Fin.snoc_castSucc]
      exact u.2.property.2.1
    · funext j
      exact Fin.snoc_castSucc (α := fun _ => Pivot m N) I u.2.val j

theorem chains_zero {I : Pivot m N} (h : weight I = 0) : chains I = 1 := by
  rw [chains_eq, h, Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => I, h, rfl, Fin.elim0⟩, ?_⟩
  intro c
  apply Subtype.ext
  funext j
  rw [Fin.eq_zero j]
  exact c.property.2.1

theorem chains_step {I : Pivot m N} (h : 0 < weight I) :
    chains I = ∑ J, if Precedes J I then chains J else 0 := by
  rw [chains_eq, sum_preds, ← Nat.sub_add_cancel h, Fintype.card_congr (splitPath _ _),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [chains_eq, ← J.property.2, Nat.add_sub_cancel]

end CriticalFeedback.Degree
