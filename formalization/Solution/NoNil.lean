module

public import Solution.BlockScaling

/-! # Exclusion of nilpotent tests for every balanced plane -/

public section
noncomputable section
open Matrix Module
namespace CriticalFeedback.Pencil

variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {P Q : Matrix κ ι ℂ} {R : Matrix κ σ ℂ}

theorem FreePair.full_tangent (h : FreePair P Q R) {a b : ℕ}
    (hn : Fintype.card ι = 2*a*b) (hs : Fintype.card σ = a+b)
    {Y : Plane (Twin σ)} (hy : finrank ℂ Y = 2*a)
    (ht : NilTest (paired P) (paired Q) (paired R) Y) :
    Function.Surjective (tangent Y) := by
  have he := ht.lower h.directions_all
  have hdim : finrank ℂ (Motion Y Y) = Fintype.card (Twin ι) := by
    rw [motion_dim,hy,Fintype.card_sum,Fintype.card_sum,hn,hs,
      show a+b+(a+b)-2*a = 2*b by omega]
    ring
  exact LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (hdim.trans_le he))

theorem FreePair.no_nil (h : FreePair P Q R) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : Fintype.card ι = 2*a*b) (hs : Fintype.card σ = a+b)
    {Y : Plane (Twin σ)} (hy : Balanced Y) (hy' : finrank ℂ Y = 2*a) :
    ¬ NilTest (paired P) (paired Q) (paired R) Y := by
  intro ht
  by_cases he : Y ≤ Y.comap leftPart
  · have hp : projected Y false ≤ inside Y false := by
      rintro _ ⟨x,hx,rfl⟩
      exact he hx
    have hle := Submodule.finrank_mono hp
    rw [hy.proj] at hle
    change projDim Y ≤ pureDim Y at hle
    have hd := components_dim Y
    have hlt := hy.le
    have hj : pureDim Y = a := by omega
    have hk : projDim Y = a := by omega
    have htop : allowed Y Y = ⊤ := by
      apply top_unique
      intro T _
      obtain ⟨D,rfl⟩ := h.full_tangent hn hs hy' ht T
      exact tangent_allowed _ _
    have heq := cost Y Y hy hy
    rw [htop,finrank_top,motion_dim,Fintype.card_sum,hj,hk,hy',hs,
      show a+b-a = b by omega,← two_mul (a+b)] at heq
    have : 0 < 2*a*b := by positivity
    omega
  · obtain ⟨c,hc,hnc⟩ := mixed_not_surjective he
    exact hnc (h.full_tangent hn hs ((LinearEquiv.finrank_map_eq _ _).trans hy')
      (ht.rescaled c hc))

end CriticalFeedback.Pencil

