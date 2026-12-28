module

public import Solution.Allocation

/-! # The equality case in the count of independent root conditions -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

@[expose] def capacity (P : CPoly) (α : Fin q → ℂ) (u v : Fin q → ℕ) (i : Fin q) :=
  if P = 0 then u i+v i else min (u i+v i) (P.roots.count (α i)+P.roots.count (-α i))

theorem pattern.capacity_bounds (h : pattern D α m u v) (hd : D.Monic)
    (hp : D ∣ P*P.comp (-X)) (i : Fin q) :
    1 ≤ capacity P α u v i ∧ max (u i) (v i) ≤ capacity P α u v i ∧
    capacity P α u v i ≤ u i+v i := by
  have ht := (h.1 i).2
  unfold capacity
  split
  · omega
  next hn =>
    have := (h.lower hd hp hn).2 i
    omega

theorem pattern.maximal (h : pattern D α m u v) (hd : D.Monic) (hp : D ∣ P*P.comp (-X)) :
    ∃ w z : Fin q → ℕ, (∀ i, w i+z i = capacity P α u v i) ∧
      grouped α ((m+1)/2) w z ∣ D*D.comp (-X) ∧ grouped α ((m+1)/2) w z ∣ P := by
  apply h.allocate hd hp
  · exact fun i => (h.capacity_bounds hd hp i).2.2
  intro hn i
  rw [capacity,ite_eq_right hn]
  exact min_le_right _ _

theorem pattern.conditional (h : pattern D α m u v) (hd : D.Monic)
    (hp : D ∣ P*P.comp (-X)) :
    q ≤ (m+1)/2+∑ i, capacity P α u v i := by
  have he : ∑ _ : Fin q, (1 : ℕ) ≤ ∑ i, capacity P α u v i :=
    sum_le_sum fun i _ => (h.capacity_bounds hd hp i).1
  simpa using he.trans (Nat.le_add_left _ ((m+1)/2))

theorem pattern.saturated (h : pattern D α m u v) (hd : D.Monic)
    (hp : D ∣ P*P.comp (-X)) (he : (m+1)/2+∑ i, capacity P α u v i ≤ q)
    (hb : u = v) :
    m = 0 ∧ (∀ i, u i = 1 ∧ v i = 1 ∧
      (P*P.comp (-X)).roots.count (α i) = 1 ∧ (P*P.comp (-X)).roots.count (-α i) = 1) := by
  have hh (i : Fin q) (_ : i ∈ univ) : 1 ≤ capacity P α u v i :=
    (h.capacity_bounds hd hp i).1
  have hs : q ≤ ∑ i, capacity P α u v i := by simpa using sum_le_sum hh
  have hk : (∑ _ : Fin q, (1 : ℕ)) = ∑ i, capacity P α u v i := by simp;omega
  refine ⟨by omega,fun i => ?_⟩
  have hc := ((sum_eq_sum_iff_of_le hh).mp hk i (mem_univ i)).symm
  have hu := (h.capacity_bounds hd hp i).2.1
  have ht := (h.1 i).2
  have hi := congrFun hb i
  have h₁ : u i = 1 := by omega
  have h₂ : v i = 1 := by omega
  rw [capacity,h₁,h₂] at hc
  split at hc
  · omega
  next hn =>
    rw [count_product hn,count_product hn,neg_neg]
    omega

theorem simple_of_count {z : ℂ} (h : P.roots.count z = 1) :
    P.eval z = 0 ∧ (derivative P).eval z ≠ 0 := by
  have hn : P ≠ 0 := by intro he;rw [he,roots_zero] at h;simp at h
  have ht := (mem_roots hn).mp (Multiset.count_pos.mp (show 0 < P.roots.count z by omega))
  refine ⟨ht,fun hz => ?_⟩
  have hu := (one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨ht,hz⟩
  rw [← count_roots,h] at hu
  omega

theorem pattern.extreme (h : pattern D α m u v) (hd : D.Monic) (hp : D ∣ P*P.comp (-X))
    (he : (m+1)/2+∑ i, capacity P α u v i ≤ q) (hb : u = v) (hg : D.natDegree = e.gap) :
    q = e.ℓ+1 ∧ ∀ hq : q = e.ℓ+1, alternant a e (hq ▸ α) ≠ 0 → ∃ β, Paired a e D P β := by
  obtain ⟨hm,hs⟩ := h.saturated hd hp he hb
  have hu (i) := (hs i).1
  have hv (i) := (hs i).2.1
  have hk := h.degree
  simp only [hm,hu,hv,zero_add,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hk
  unfold Grades.gap at hg
  have hq : q = e.ℓ+1 := by omega
  refine ⟨hq,?_⟩
  subst q
  intro _ halt
  refine ⟨α,h.signed.1,h.signed.2,?_,fun i => ?_,halt⟩
  · rw [hd.leadingCoeff,map_one,one_mul]
    simpa only [hm,hu,hv,pow_one,pow_zero,one_mul] using h.2.2
  obtain ⟨hx,hy⟩ := simple_of_count (hs i).2.2.1
  exact ⟨hx,hy,(simple_of_count (hs i).2.2.2).2⟩

end CriticalFeedback.Reflection
