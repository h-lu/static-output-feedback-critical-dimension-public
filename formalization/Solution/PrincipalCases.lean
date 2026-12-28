module

public import Solution.ConstructionBranches
public import Solution.NestedExclusion

/-! # Assembly of the ordered constructions and their consequences -/
public section
noncomputable section

namespace CriticalFeedback.Classification

variable {m p : ℕ}

theorem reflected_missing (h : reflected m p) :
    ∃ (k : ℤ) (V : Mat RF m (m+p)), Bridge.Missing k V := by
  obtain ⟨rfl,a,ha,he⟩ := h
  have hp : 0 < p := by omega
  obtain ⟨R,hr⟩ := Reflection.reflectedPair a p ha he
  exact ⟨_,_,((Bridge.changesOfVariable 3 p (by decide) hp).2 R hr).1⟩

theorem orderedConstruction : OrderedConstruction := by
  intro m p h
  rcases h with ht | he | hd | hr
  · exact two_missing ht
  · exact evenPair_missing he
  · exact dilation_missing hd
  exact reflected_missing hr

theorem route.margin (h : route m p) (hm : 0 < m) (hp : 0 < p) : Margin m p hm hp := by
  obtain ⟨k,V,hV⟩ := orderedConstruction m p h
  exact Bridge.proposition21 m p hm hp V k hV

theorem evenMargin : EvenMargin := by
  intro m p hm hp he
  rcases (completeCases m p hm hp).1.mp he with h | h
  · exact h.margin hm hp
  exact (h.margin hp hm).swap

theorem evenWitness : EvenWitness := by
  intro m p hm hp he
  exact Bridge.witness_of_margin hm hp (evenMargin m p hm hp he)

theorem assignment_of_odd (hm : 0 < m) (hp : 0 < p) (h : Odd (Degree.count m p)) :
    Assignment m p :=
  ⟨Degree.good m p,Degree.oddAssignment m p hm hp h⟩

theorem dense_iff_odd (hm : 0 < m) (hp : 0 < p) :
    Dense (stabilizable m p hm hp) ↔ Odd (Degree.count m p) := by
  obtain ⟨hd,hn⟩ := densityConsequences m p hm hp
  refine ⟨fun hs => ?_,fun h => (hd (assignment_of_odd hm hp h)).1⟩
  by_contra he
  exact hn (evenMargin m p hm hp (Nat.not_odd_iff_even.mp he)) hs

end CriticalFeedback.Classification
