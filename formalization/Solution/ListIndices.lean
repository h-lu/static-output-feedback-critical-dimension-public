module

public import Solution.ListFrames

/-!
# Bounds for the sum of distinct coefficient indices

The first possible sum is attained only on the initial segment.
The bounds apply separately to both lists.
-/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation

theorem sum_fin_val (n : ℕ) : ∑ i : Fin n, i.val = n.choose 2 := by
  rw [← show ∑ i : Fin n, id (i.val) = ∑ i : Fin n, i.val from rfl,
    Fin.sum_univ_eq_sum_range, Nat.choose_two_right]
  exact Finset.sum_range_id n

theorem choose2_cast (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n:ℤ) * ((n:ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    linear_combination ih

theorem lower_indices {ι : Type} (s : Finset ι) (f : ι → ℕ)
    (h : Set.InjOn f s) :
    s.card.choose 2 ≤ ∑ i ∈ s, f i ∧
    (s.card.choose 2 = ∑ i ∈ s, f i → ∀ i ∈ s, f i < s.card) := by
  let t := s.image f
  have he : t.card = s.card := Finset.card_image_iff.mpr h
  let e := t.orderEmbOfFin he
  have hle (j : Fin s.card) : j.val ≤ e j := by
    have hp {n : ℕ} (g : Fin n ↪o ℕ) (i : Fin n) : i.val ≤ g i := by
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        induction i using Fin.induction with
        | zero => simp
        | succ i ih =>
          have hi := g.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
          simp only [Fin.val_castSucc,Fin.val_succ] at *
          omega
    exact hp e j
  have hu : ∑ i ∈ s, f i = ∑ j, e j := by
    calc
      _ = ∑ j ∈ t, j := (Finset.sum_image (f := id) h).symm
      _ = ∑ j ∈ univ.image e, j := by rw [t.image_orderEmbOfFin_univ he]
      _ = _ := Finset.sum_image (f := id) e.injective.injOn
  rw [hu,← sum_fin_val]
  refine ⟨Finset.sum_le_sum (fun j _ => hle j),?_⟩
  intro hsum i hi
  obtain ⟨j,hj⟩ : ∃ j, e j = f i := by
    change f i ∈ Set.range e
    rw [t.range_orderEmbOfFin he]
    exact Finset.mem_image_of_mem f hi
  rw [← hj,← (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum j (mem_univ _)]
  exact j.isLt

theorem upper_indices {ι : Type} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (h : Set.InjOn f s) (hl : ∀ i ∈ s, f i ≤ n) :
    (∑ i ∈ s, f i) + s.card.choose 2 ≤ s.card*n := by
  have hu : Set.InjOn (fun i => n - f i) s := by
    intro i hi j hj he
    simp only at he
    exact h hi hj (by have := hl i hi;have := hl j hj;omega)
  refine (Nat.add_le_add_left (lower_indices _ _ hu).1 _).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl (fun i hi => Nat.add_sub_of_le (hl i hi))).trans
    (by simp)

theorem index_identity {d : Size} (hd : d.valid) {k l : ℕ} (hkl : k+l=d.m) (s : ℕ) :
    (k:ℤ)*d.D + (l:ℤ)*d.dG - (ν k l:ℤ) - s =
      gradeBound d ((k:ℤ)-d.a) ((s:ℤ)-ν k l) := by
  have hL : (d.m:ℤ)*d.p = 2*(d.L:ℤ)+d.e := by exact_mod_cast hd.n_eq
  have hg : (d.dG:ℤ) = (d.a:ℤ) + d.b - 1 + d.e := by
    have := hd.1
    unfold Size.dG Size.D
    omega
  have hl : (l:ℤ) = 2*(d.a:ℤ)+d.e-k := by unfold Size.m at hkl;omega
  unfold Size.m Size.p at hL
  unfold gradeBound Size.D ν
  rw [hg]
  push_cast at *
  have he : (d.L:ℤ) = 2*(d.a:ℤ)*d.b+d.a+d.e*d.b := by linarith
  rw [he]
  linear_combination -choose2_cast k - choose2_cast l + ((k:ℤ) + d.b - d.a - l) * hl

end CriticalFeedback.Dilation

