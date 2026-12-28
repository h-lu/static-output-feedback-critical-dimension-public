module

public import Solution.RootGroups

/-! # Existence of a sign pattern and exact divisibility tests for its factors -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

theorem grouped_out {z : ℂ} (hz : z ≠ 0) (h : ∀ i, z^2 ≠ (α i)^2) (m : ℕ) (u v : Fin q → ℕ) :
    (grouped α m u v).roots.count z = 0 := by
  rw [grouped_count,ite_eq_right hz,zero_add]
  apply sum_eq_zero
  intro i _
  have hn := mt sq_eq_sq_iff_eq_or_eq_neg.mpr (h i)
  simp [(not_or.mp hn).1,(not_or.mp hn).2]

theorem distinctSigns.le_roots (hs : distinctSigns α) (m : ℕ) (u v : Fin q → ℕ)
    {s : Multiset ℂ} (hm : m ≤ s.count 0) (hu : ∀ i, u i ≤ s.count (α i))
    (hv : ∀ i, v i ≤ s.count (-α i)) : (grouped α m u v).roots ≤ s := by
  obtain ⟨hz,hp,hn⟩ := hs.counts m u v
  apply Multiset.le_iff_count.mpr
  intro z
  by_cases hb : z = 0
  · rw [hb,hz];exact hm
  by_cases hc : ∃ i, z^2 = (α i)^2
  · obtain ⟨i,hi⟩ := hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with rfl|rfl
    · rw [hp];exact hu _
    rw [hn];exact hv _
  rw [grouped_out hb (not_exists.mp hc)]
  exact Nat.zero_le _

theorem root_pattern (hd : D.Monic) :
    ∃ (q m : ℕ) (α : Fin q → ℂ) (u v : Fin q → ℕ), pattern D α m u v := by
  let S := (D.roots.toFinset.erase 0).image fun z => z^2
  let b (i : Fin S.card) := S.equivFin.symm i
  have he (i : Fin S.card) : ∃ z, z ∈ D.roots.toFinset.erase 0 ∧ z^2 = (b i).val :=
    mem_image.mp (b i).property
  choose α hα hsq using he
  let u i := D.roots.count (α i)
  let v i := D.roots.count (-α i)
  let m := D.roots.count 0
  have hs : distinctSigns α := by
    refine ⟨fun i => (mem_erase.mp (hα i)).1,fun i j hij => ?_⟩
    exact S.equivFin.symm.injective (Subtype.ext ((hsq i).symm.trans (hij.trans (hsq j))))
  refine ⟨S.card,m,α,u,v,fun i => ⟨hs.1 i,lt_of_lt_of_le (Multiset.count_pos.mpr
    (Multiset.mem_toFinset.mp (mem_erase.mp (hα i)).2)) (Nat.le_add_right _ _)⟩,hs.2,?_⟩
  have hr : D.roots = (grouped α m u v).roots := by
    apply le_antisymm _ (hs.le_roots m u v le_rfl (fun _ => le_rfl) (fun _ => le_rfl))
    apply Multiset.le_iff_count.mpr
    intro z
    obtain ⟨hz,hp,hn⟩ := hs.counts m u v
    by_cases h0 : z = 0
    · rw [h0,hz]
    by_cases h : z ∈ D.roots
    · have hmem : z^2 ∈ S := mem_image.mpr ⟨z,mem_erase.mpr ⟨h0,Multiset.mem_toFinset.mpr h⟩,rfl⟩
      let i := S.equivFin ⟨z^2,hmem⟩
      have hi : z^2 = (α i)^2 := by rw [hsq];simp [i,b]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hj|hj
      · rw [hj,hp]
      rw [hj,hn]
    rw [Multiset.count_eq_zero.mpr h]
    exact Nat.zero_le _
  change D = grouped α m u v
  exact ((IsAlgClosed.splits D).eq_prod_roots_of_monic hd).trans
    (by rw [hr,← (IsAlgClosed.splits _).eq_prod_roots_of_monic (grouped_monic _ _ _ _)])

theorem roots_dvd {U V : CPoly} (hu : U.Monic) (hv : V ≠ 0) :
    U ∣ V ↔ U.roots ≤ V.roots := by
  conv_lhs => lhs;rw [(IsAlgClosed.splits U).eq_prod_roots_of_monic hu]
  exact Multiset.prod_X_sub_C_dvd_iff_le_roots hv _

theorem count_neg (P : CPoly) (z : ℂ) :
    (P.comp (-X)).roots.count z = P.roots.count (-z) := by
  rw [roots_comp_neg_X]
  simpa only [neg_neg] using
    Multiset.count_map_eq_count' (fun x : ℂ => -x) P.roots neg_injective (-z)

theorem product_ne (hP : P ≠ 0) : P*P.comp (-X) ≠ 0 :=
  mul_ne_zero hP fun h => hP (by rw [← comp_neg_X_comp_neg_X P,h,zero_comp])

theorem count_product (hP : P ≠ 0) (z : ℂ) :
    (P*P.comp (-X)).roots.count z = P.roots.count z + P.roots.count (-z) := by
  rw [roots_mul (product_ne hP),Multiset.count_add,count_neg]

theorem pattern.signed (h : pattern D α m u v) : distinctSigns α :=
  ⟨fun i => (h.1 i).1,h.2.1⟩

theorem pattern.degree (h : pattern D α m u v) : D.natDegree = m+∑ i, (u i + v i) :=
  h.2.2 ▸ grouped_degree _ _ _ _

theorem pattern.trace (h : pattern D α m u v) (hd : D.Monic)
    (ht : 1 ≤ D.natDegree) (hc : D.coeff (D.natDegree-1) = 0) :
    ∑ i, ((u i : ℂ) - v i)*α i = 0 := by
  have he := (IsAlgClosed.splits D).nextCoeff_eq_neg_sum_roots_of_monic hd
  rw [nextCoeff_of_natDegree_pos ht,hc,eq_comm,neg_eq_zero] at he
  rw [← grouped_sum α m u v,← show D = grouped α m u v from h.2.2,he]

end CriticalFeedback.Reflection
