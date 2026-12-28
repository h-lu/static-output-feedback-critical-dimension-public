module

public import Solution.BetaBound

/-! # Simultaneous uniform estimates for both scalar charts -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection

theorem bounds : Bounds := by
  intro a e M y χ ha hg hm hr
  obtain ⟨δ,B,c,hδ,hd,hB,hc,h⟩ := lower_norm ha hg hm hr
  obtain ⟨D,hD,hb⟩ := beta_bound ha hg
  let F := Real.sqrt (e.s₀+1:ℝ)*2
  let U := max (max B (2/c)) (max F D)
  have h₁ : B ≤ U := le_max_of_le_left (le_max_left _ _)
  have h₂ : 2/c ≤ U := le_max_of_le_left (le_max_right _ _)
  have h₃ : F ≤ U := le_max_of_le_right (le_max_left _ _)
  have h₄ : D ≤ U := le_max_of_le_right (le_max_right _ _)
  refine ⟨min δ (1/2),U,by positivity,(min_le_left _ _).trans_lt hd,hB.trans_le h₁,?_⟩
  intro ρ lam hp hρ hl v hv
  obtain ⟨he,hn,ht,he'⟩ := h ρ lam hp (hρ.trans_le (min_le_left _ _))
    (hl.trans_le (min_le_left _ _)) v hv
  have hu := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le (K₀ a))
  exact ⟨fun i hi hk => (he.1 i hi hk).trans hu,he.2.trans hu,hn,
    ht.trans (mul_le_mul_of_nonneg_right h₂ hn.le),
    (he.pi_bound hv.2.1 he').trans (mul_le_mul_of_nonneg_right h₃ hn.le),
    (hb _ (hl.le.trans (min_le_right _ _)) _ _ _ _ hv hn).trans
      (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))⟩

end CriticalFeedback.Reflection
