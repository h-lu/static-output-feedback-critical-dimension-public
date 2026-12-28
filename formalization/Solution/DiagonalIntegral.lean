module

public import Solution.FreeParameters
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Diagonal entries of a nilpotent matrix

If the off-diagonal entries lie in a subfield then the diagonal entries
are integral over it. In the equation given by each diagonal entry of
the vanishing power, all walks except the stationary one have lower
total degree in the diagonal entries.
-/

public section
noncomputable section
open Matrix
open scoped Pointwise

namespace CriticalFeedback.Pencil
variable {K : Subfield ℂ}

theorem product_in_power {ι : Type} {f : ι → ℂ} {W : Submodule K ℂ}
    (h : ∀ i, f i ∈ W) (u : Finset ι) : (∏ i ∈ u, f i) ∈ W ^ u.card := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Submodule.mem_one]
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (h _) ih

theorem power_stable (s : Finset ℂ) (W : Submodule K ℂ)
    (hw : W = Submodule.span K (s : Set ℂ)) (n : ℕ)
    (h : ∀ x ∈ s, x^(n+1) ∈ W^n) : W^(s.card*n+1) ≤ W^(s.card*n) := by
  classical
  conv_lhs => rw [hw,Submodule.span_pow]
  rw [Submodule.span_le]
  intro z hz
  obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hz
  obtain ⟨x,hx,hx'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (t := s) (s := Finset.univ) (f := f) (fun i _ => hf i)
    (show s.card*n < Finset.univ.card by simp)
  let u := Finset.univ.filter fun i => f i = x
  have hn : n+1 ≤ u.card := hx'
  have he (i) : f i ∈ W := hw.symm ▸ Submodule.subset_span (hf i)
  have ha : (∏ i ∈ u, f i) ∈ W^(u.card-1) := by
    rw [Finset.prod_eq_pow_card (b := x) (fun i hi => (Finset.mem_filter.mp hi).2)]
    have hpow := Submodule.mul_mem_mul (h x hx)
      (W.pow_mem_pow (show x ∈ W by rw [hw]; exact Submodule.subset_span hx) (u.card-(n+1)))
    rw [← pow_add,← pow_add,Nat.add_sub_of_le hn,
        show n+(u.card-(n+1)) = u.card-1 by omega] at hpow
    exact hpow
  have ht := Submodule.mul_mem_mul (product_in_power he (Finset.univ \ u)) ha
  have hle := Finset.card_le_univ u
  rw [Fintype.card_fin] at hle
  rw [Finset.prod_sdiff (Finset.subset_univ u),← pow_add,
    Finset.card_sdiff_of_subset (Finset.subset_univ u),Finset.card_univ,Fintype.card_fin,
    show (s.card*n+1-u.card) + (u.card-1) = s.card*n by omega] at ht
  exact ht

theorem integral_of_powers (K : Subfield ℂ) (s : Finset ℂ) (hs : 1 ∈ s) (n : ℕ)
    (h : ∀ x ∈ s, x^(n+1) ∈ (Submodule.span K (s : Set ℂ))^n) :
    ∀ x ∈ s, IsIntegral K x := by
  let W := Submodule.span K (s : Set ℂ)
  have hw := power_stable s W rfl n h
  have hne : W ^ (s.card*n) ≠ ⊥ := by
    have hp := W.pow_mem_pow (show (1 : ℂ) ∈ W from Submodule.subset_span hs) (s.card*n)
    intro e
    simp [e] at hp
  intro x hx
  apply isIntegral_of_smul_mem_submodule _ hne ((Submodule.fg_span (s.finite_toSet)).pow _) x
  intro y hy
  apply hw
  rw [pow_succ']
  exact Submodule.mul_mem_mul (show x ∈ W from Submodule.subset_span hx) hy

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem power_entry {W : Submodule K ℂ} (ha : ∀ i j, A i j ∈ W)
    (k : ℕ) (i j : ι) : (A^k) i j ∈ W^k := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split
    · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
    · exact (1 : Submodule K ℂ).zero_mem
  | succ k ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply]
    exact Submodule.sum_mem _ fun r _ => Submodule.mul_mem_mul (ha _ _) (ih r)

theorem power_entry_diag {W : Submodule K ℂ} (ha : ∀ i j, A i j ∈ W)
    (ho : ∀ i j, i ≠ j → A i j ∈ K) (k : ℕ) (i : ι) :
    (A^(k+1)) i i - A i i ^ (k+1) ∈ W^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' A, Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      pow_succ' (A i i),add_sub_assoc,← mul_sub]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro j hj
      exact (W^(k+1)).smul_mem (⟨A i j,ho i j (Finset.mem_erase.mp hj).1.symm⟩ : K)
        (power_entry ha _ j i)
    · rw [pow_succ' W]
      exact Submodule.mul_mem_mul (ha i i) ih

theorem integral_diagonal (K : Subfield ℂ) (ho : ∀ i j, i ≠ j → A i j ∈ K)
    {n : ℕ} (hn : A^(n+1) = 0) (i : ι) : IsIntegral K (A i i) := by
  classical
  let s := insert 1 (Finset.univ.image fun j => A j j)
  let W := Submodule.span K (s : Set ℂ)
  have hs : (1 : ℂ) ∈ s := Finset.mem_insert_self _ _
  have hd (j : ι) : A j j ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hw : (1 : ℂ) ∈ W := Submodule.subset_span hs
  have ha (j k) : A j k ∈ W := by
    by_cases he : j = k
    · subst k; exact Submodule.subset_span (hd j)
    have hz : A j k * 1 ∈ W := W.smul_mem (⟨A j k,ho j k he⟩ : K) hw
    rwa [mul_one] at hz
  refine integral_of_powers K s hs n ?_ _ (hd i)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · simpa using W.pow_mem_pow hw n
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  have he := power_entry_diag ha ho n j
  rw [hn,Matrix.zero_apply,zero_sub] at he
  exact (W^n).neg_mem_iff.mp he

end CriticalFeedback.Pencil
