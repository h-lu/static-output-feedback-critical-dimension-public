module

public import Solution.MarkAlternant

/-! # The signed cofactor expansion in the recurrence basis -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
open Bridge

theorem termExpansion : TermExpansion := by
  intro d l s hd hl _ q c G hq hg
  have ht (j u : ℕ) : ∃ p, j+u ≤ s → embed p = termCoefficient s q c G j u ∧
      grade (termBound d l j u) p := by
    by_cases h : j+u ≤ s
    · obtain ⟨p,hp,he⟩ := term_grade hl hq.1.ne hg.2.2.2.1 j u h
      exact ⟨p,fun _ => ⟨he,hp⟩⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose D hD using ht
  refine ⟨D,hD,?_,?_⟩
  · intro _
    apply embed_injective
    rw [(hD 0 0 (by omega)).1,term_zero _ _ _ _ _ (by omega),ite_eq_left rfl,twist_embed hq.1.ne]
  apply coverHom.injective
  apply mul_left_cancel₀ (sub_ne_zero.mpr (sub_ne_zero.mp diff_ne).symm)
  rw [alternating_cofactor hl hq hg,cutH_eq,lifted_sum,map_mul embed,embed_C,
    map_mul coverHom (algebraMap ℝ RF _)]
  simp only [alternating_sum,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro u hu
  have h : j+u ≤ s := by rw [mem_range] at hj hu;omega
  obtain ⟨he,hp⟩ := alternating_term hd hl hg.1 q c G h
  rw [alternating_left,hp,map_mul embed,(hD j u h).1,← he]
  simp only [map_mul]
  ring

end CriticalFeedback.Dilation
