module

public import Solution.TwinSpaces

/-!
# A vector of minimal support

If a plane is not invariant under the projection onto a summand, choose a
vector witnessing this with as few nonzero coordinates as possible.
Every vector in the plane supported there is proportional to it.
-/

public section
noncomputable section
namespace CriticalFeedback.Pencil
variable {ι : Type} [Fintype ι]

theorem minimal_support {U W : Plane ι} (h : ¬ U ≤ W) :
    ∃ x ∈ U, x ∉ W ∧ ∀ z ∈ U, (∀ i, x i = 0 → z i = 0) → ∃ c : ℂ, z = c • x := by
  classical
  let s (x : Space ι) := Finset.univ.filter fun i => x i ≠ 0
  have he : ∃ n, ∃ x ∈ U, x ∉ W ∧ (s x).card = n := by
    obtain ⟨x,hx,hw⟩ := IsConcreteLE.not_le_iff_exists.mp h
    exact ⟨_,x,hx,hw,rfl⟩
  obtain ⟨x,hx,hw,hmin⟩ := Nat.find_spec he
  refine ⟨x,hx,hw,?_⟩
  intro z hz hs
  have hsmall (j : ι) (hj : x j ≠ 0) : z - (z j / x j) • x ∈ W := by
    let y := z - (z j / x j) • x
    have hy : y ∈ U := U.sub_mem hz (U.smul_mem _ hx)
    have hsub : s y ⊆ s x := by
      simp only [s,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
      exact fun i hi hix => hi (by simp [y,hix,hs i hix])
    have hss : s y ⊂ s x := (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨j,by simp [s,hj],by simp [s,y,div_mul_cancel₀ _ hj]⟩
    by_contra hn
    exact (Finset.card_lt_card hss).not_ge
      (hmin.trans_le (Nat.find_min' he ⟨y,hy,hn,rfl⟩))
  have hn : x ≠ 0 := fun e => hw (e.symm ▸ W.zero_mem)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hzero
    exact hn (funext hzero)
  refine ⟨z i / x i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hj : x j = 0
  · rw [hs j hj,hj,mul_zero]
  have hu := W.sub_mem (hsmall i hi) (hsmall j hj)
  rw [sub_sub_sub_cancel_left,← sub_smul] at hu
  have heq : z j / x j - z i / x i = 0 := by
    by_contra hne
    exact hw ((W.smul_mem_iff hne).mp hu)
  exact (div_eq_iff hj).mp (sub_eq_zero.mp heq)

@[expose] def leftPart : L (Twin ι) (Twin ι) := (put false).comp (pick false)

theorem mixed_vector {Y : Plane (Twin ι)} (h : ¬ Y ≤ Y.comap leftPart) :
    ∃ x ∈ Y, (∃ i, x (.inl i) ≠ 0) ∧ (∃ j, x (.inr j) ≠ 0) ∧
      ∀ z ∈ Y, (∀ i, x i = 0 → z i = 0) → ∃ c : ℂ, z = c • x := by
  obtain ⟨x,hx,hw,hmin⟩ := minimal_support h
  change leftPart x ∉ Y at hw
  refine ⟨x,hx,?_,?_,hmin⟩
  · by_contra! he
    have hz : pick false x = 0 := funext he
    exact hw (by simp [leftPart,hz])
  · by_contra! he
    have hz : pick true x = 0 := funext he
    have heq := decomposition false x
    rw [show (!false) = true by rfl,hz,map_zero,add_zero] at heq
    exact hw (show put false (pick false x) ∈ Y from heq.symm ▸ hx)

end CriticalFeedback.Pencil

