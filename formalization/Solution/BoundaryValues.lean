module

public import Solution.BoundaryGrade

/-! # Exact integral and highest coefficient on the boundary -/

public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Dilation

theorem boundaryValues : BoundaryValues := by
  intro d l s hd hl hs q c G B hq hg hb
  obtain ⟨D,hD,h₀,hB⟩ := termExpansion d l s hd hl hs q c G hq hg
  have he := embed_injective (hb.trans hB)
  subst B
  have hv (j u : ℕ) (hj : j ∈ range (s+1)) (hu : u ∈ range (s+1-j)) :
      j+u ≤ s := by rw [mem_range] at hj hu;omega
  constructor
  · intro hi
    simp only [sc_scale,sc_sum]
    rw [sum_eq_zero,mul_zero]
    exact fun j hj => sum_eq_zero fun u hu =>
      boundary_vanish hd (.inl hi) (hD j u (hv j u hj hu)).2
  intro hi
  have hg' := graph_leading hd (by omega) hi hq.1.ne hg
  have hw := hg.2.2.2.1.pivot_bound hd
  have ht : (D 0 0).coeff d.L = G.ξ * q^d.L := by rw [h₀ hi,φ_top hq.1.ne c hw,hg']
  have hk : (D 0 0).natDegree ≤ d.L := by
    rw [h₀ hi]
    exact grade_nat.mp ((grade_nat.mpr hw).twist q c 1)
  have hL : d.L+l.i+0+0-d.a = d.L := by omega
  refine ⟨hg',?_,?_,?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact natDegree_sum_le_of_forall_le _ _ fun u hu =>
      boundary_bound hd hi (hD j u (hv j u hj hu)).2
  · simp only [sc_scale,sc_sum]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),
      sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),hL,sc_top hk,ht]
    · ring
    · intro u hu h
      exact boundary_vanish hd (.inr (by omega)) (hD 0 u (hv 0 u (mem_range.mpr (by omega)) hu)).2
    intro j hj h
    exact sum_eq_zero fun u hu => boundary_vanish hd (.inr (by omega)) (hD j u (hv j u hj hu)).2
  simp only [coeff_C_mul,finsetSum_coeff]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),
    sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),hL,two_mul,P_product_top _ hk,ht]
  · ring
  · intro u hu h
    have h' := hv 0 u (mem_range.mpr (by omega)) hu
    have hz : D 0 u = 0 := by
      apply embed_injective
      rw [(hD _ _ h').1,term_zero _ _ _ _ _ (by omega),ite_eq_right h,map_zero]
    rw [hz,mul_zero,coeff_zero]
  intro j hj h
  exact sum_eq_zero fun u hu => boundary_lower hd hi h (hD j u (hv j u hj hu)).2

end CriticalFeedback.Dilation
