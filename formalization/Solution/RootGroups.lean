module

public import Solution.DividedDifference

/-! # Grouping a multiset of complex roots by opposite signs -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

@[expose] def grouped {R : Type} [CommRing R] {q : ℕ} (α : Fin q → R) (m : ℕ)
    (u v : Fin q → ℕ) : Polynomial R :=
  X^m * ∏ i, ((X-C (α i))^(u i)*(X+C (α i))^(v i))

@[expose] def distinctSigns (α : Fin q → ℂ) :=
  (∀ i, α i ≠ 0) ∧ Function.Injective (fun i => (α i)^2)

theorem grouped_monic {R : Type} [CommRing R] [Nontrivial R] (α : Fin q → R) (m : ℕ)
    (u v : Fin q → ℕ) : (grouped α m u v).Monic :=
  (monic_X_pow _).mul (monic_prod_of_monic _ _ fun _ _ =>
    ((monic_X_sub_C _).pow _).mul ((monic_X_add_C _).pow _))

theorem roots_product {ι : Type} (s : Finset ι) (f : ι → CPoly) (hf : ∀ i, f i ≠ 0) :
    (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,roots_mul (mul_ne_zero (hf i)
      (prod_ne_zero_iff.mpr fun j _ => hf j)),ih]

theorem grouped_roots (α : Fin q → ℂ) (m : ℕ) (u v : Fin q → ℕ) :
    (grouped α m u v).roots = m • ({0} : Multiset ℂ) +
      ∑ i, (u i • ({α i} : Multiset ℂ) + v i • ({-α i} : Multiset ℂ)) := by
  have h (i : Fin q) := mul_ne_zero ((monic_X_sub_C (α i)).pow (u i)).ne_zero
    ((monic_X_add_C (α i)).pow (v i)).ne_zero
  rw [grouped,roots_mul (grouped_monic α m u v).ne_zero,roots_X_pow,roots_product _ _ h]
  congr 1
  exact sum_congr rfl fun i _ => by rw [roots_mul (h i),roots_pow,roots_pow,roots_X_sub_C,roots_X_add_C]

theorem grouped_degree (α : Fin q → ℂ) (m : ℕ) (u v : Fin q → ℕ) :
    (grouped α m u v).natDegree = m+∑ i, (u i+v i) := by
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots,grouped_roots,
    Multiset.card_add,Multiset.card_sum]
  simp only [Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,mul_one]

theorem grouped_sum (α : Fin q → ℂ) (m : ℕ) (u v : Fin q → ℕ) :
    (grouped α m u v).roots.sum = ∑ i, ((u i : ℂ)-v i)*α i := by
  rw [grouped_roots,Multiset.sum_add,Multiset.sum_sum]
  simp only [Multiset.sum_nsmul,Multiset.sum_singleton,Multiset.sum_add,smul_zero,zero_add,
    nsmul_eq_mul,mul_neg,sub_eq_add_neg,add_mul,neg_mul]

theorem grouped_count (α : Fin q → ℂ) (m : ℕ) (u v : Fin q → ℕ) (z : ℂ) :
    (grouped α m u v).roots.count z =
      (if z=0 then m else 0)+∑ i, ((if z=α i then u i else 0)+(if z= -α i then v i else 0)) := by
  rw [grouped_roots,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton]
  congr 1
  · split <;> simp
  change Multiset.countAddMonoidHom z _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change Multiset.count z _ = _
  simp [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton]

theorem distinctSigns.sep (hs : distinctSigns α) (i j : Fin q) (he : i ≠ j) :
    α i ≠ α j ∧ α i ≠ -α j :=
  ⟨fun h => he (hs.2 (by dsimp only;rw [h])),fun h => he (hs.2 (by dsimp only;rw [h,neg_sq]))⟩

theorem distinctSigns.counts (hs : distinctSigns α) (m : ℕ) (u v : Fin q → ℕ) :
    (grouped α m u v).roots.count 0 = m ∧
    (∀ i, (grouped α m u v).roots.count (α i) = u i) ∧
    ∀ i, (grouped α m u v).roots.count (-α i) = v i := by
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · rw [grouped_count,sum_eq_zero]
    · simp
    intro i _
    simp [(hs.1 i).symm,(neg_ne_zero.mpr (hs.1 i)).symm]
  · rw [grouped_count,sum_eq_single i]
    · simp [hs.1 i,(neg_ne_self.mpr (hs.1 i)).symm]
    · intro j _ hj
      simp [(hs.sep i j hj.symm).1,(hs.sep i j hj.symm).2]
    simp
  rw [grouped_count,sum_eq_single i]
  · simp [hs.1 i,neg_ne_self.mpr (hs.1 i)]
  · intro j _ hj
    have h : -α i ≠ α j := fun h => (hs.sep i j hj.symm).2 (neg_eq_iff_eq_neg.mp h)
    simp [h,(hs.sep i j hj.symm).1]
  simp

end CriticalFeedback.Reflection
