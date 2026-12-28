module

public import Solution.RootPattern

/-! # Selecting a monic common factor with prescribed counts at the opposite pairs -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

theorem pattern.counts (h : pattern D α m u v) :
    D.roots.count 0 = m ∧ (∀ i, D.roots.count (α i) = u i) ∧
      ∀ i, D.roots.count (-α i) = v i := by
  rw [show D = grouped α m u v from h.2.2]
  exact h.signed.counts _ _ _

theorem pattern.lower (h : pattern D α m u v) (hd : D.Monic)
    (hp : D ∣ P*P.comp (-X)) (hn : P ≠ 0) :
    (m+1)/2 ≤ P.roots.count 0 ∧
      ∀ i, max (u i) (v i) ≤ P.roots.count (α i) + P.roots.count (-α i) := by
  have hs := Multiset.le_iff_count.mp ((roots_dvd hd (product_ne hn)).mp hp)
  obtain ⟨hz,hr,hl⟩ := h.counts
  constructor
  · have ht := hs 0
    rw [hz,count_product hn,neg_zero] at ht
    omega
  intro i
  have hr' := hs (α i)
  have hl' := hs (-α i)
  rw [hr,count_product hn] at hr'
  rw [hl,count_product hn,neg_neg] at hl'
  omega

theorem pattern.allocate (h : pattern D α m u v) (hd : D.Monic)
    (hp : D ∣ P*P.comp (-X)) (r : Fin q → ℕ)
    (hr : ∀ i, r i ≤ u i + v i)
    (hr' : P ≠ 0 → ∀ i, r i ≤ P.roots.count (α i) + P.roots.count (-α i)) :
    ∃ w z : Fin q → ℕ, (∀ i, w i+z i = r i) ∧
      grouped α ((m+1)/2) w z ∣ D*D.comp (-X) ∧ grouped α ((m+1)/2) w z ∣ P := by
  let w (i : Fin q) := min (r i) (P.roots.count (α i))
  let z (i : Fin q) := r i-w i
  have he (i) : w i+z i = r i := Nat.add_sub_of_le (min_le_left _ _)
  have ht (i) : w i+z i ≤ u i+v i := (he i).trans_le (hr i)
  refine ⟨w,z,he,?_,?_⟩
  · obtain ⟨hz,hu,hv⟩ := h.counts
    apply (roots_dvd (grouped_monic _ _ _ _) (product_ne hd.ne_zero)).mpr
    apply h.signed.le_roots
    · rw [count_product hd.ne_zero,neg_zero,hz];omega
    · intro i
      rw [count_product hd.ne_zero,hu,hv]
      have := ht i;omega
    intro i
    rw [count_product hd.ne_zero,neg_neg,hv,hu]
    have := ht i;omega
  by_cases hn : P = 0
  · rw [hn];exact dvd_zero _
  apply (roots_dvd (grouped_monic _ _ _ _) hn).mpr
  refine h.signed.le_roots _ _ _ (h.lower hd hp hn).1 (fun _ => min_le_right _ _) ?_
  intro i
  have := hr' hn i
  unfold z w
  omega

theorem allocation : Allocation := by
  intro D P hd ht hc hp
  refine ⟨root_pattern hd,?_⟩
  intro q m α u v h
  have hq : q ≤ ∑ i, max (u i) (v i) := by
    simpa using sum_le_sum (s := univ) (f := fun _ : Fin q => 1)
      (g := fun i => max (u i) (v i)) (fun i _ => by have := (h.1 i).2;omega)
  obtain ⟨w,z,hz,hu,hv⟩ := h.allocate hd hp (fun i => max (u i) (v i))
    (by intro;omega) (fun hn => (h.lower hd hp hn).2)
  refine ⟨hq.trans (Nat.le_add_left _ _),h.trace hd ht hc,_,grouped_monic _ _ _ _,hu,hv,?_⟩
  rw [grouped_degree,requiredRoots]
  simp only [hz]

end CriticalFeedback.Reflection
