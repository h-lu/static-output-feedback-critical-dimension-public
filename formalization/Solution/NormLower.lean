module

public import Solution.ScaledMoments

/-! # Dominance of a detected moment over the truncation error -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}

theorem small_power {n k : ℕ} {ρ b c B R : ℝ} (hn : n < k)
    (hp : 0 < ρ) (hu : ρ ≤ 1) (hc : 0 < c) (hB : 0 < B)
    (hr : ρ ≤ c*b/(2*B)) (hl : b*ρ^n ≤ R) :
    2*(B*ρ^k) ≤ c*R := by
  have ht := (le_div_iff₀ (by positivity : 0 < 2*B)).mp hr
  calc
    _ ≤ 2*(B*ρ^(n+1)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hu hn) hB.le) (by norm_num)
    _ = ρ*(2*B)*ρ^n := by rw [pow_succ];ring
    _ ≤ c*b*ρ^n := mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le _)
    _ ≤ c*R := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl hc.le

theorem lower_norm (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hr : Rule a M y χ) :
    ∃ δ B c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < B ∧ 0 < c ∧
      ∀ ρ lam : ℝ, 0 < ρ → ρ < δ → |lam+1| < δ → ∀ v : Chart, v.ok a e y χ ρ lam →
        let N := v.normN a e lam
        v.Errors a e M ρ lam B ∧ 0 < N ∧ ρ^e.g*v.core.T e a lam ρ ≤ (2/c)*N ∧
          B*ρ^(K₀ a) ≤ N := by
  obtain ⟨B,hB,hE⟩ := uniform_errors ha hg hr
  obtain ⟨c,δ,hc,hδ,hs⟩ := separated_moment ha hm hg
  obtain ⟨b,_,hb,_,ht⟩ := uniformCore a e ha hg
  let δ' := min (1/2:ℝ) (min δ (c*b/(2*B)))
  refine ⟨δ',B,c,by unfold δ';positivity,(min_le_left _ _).trans_lt (by norm_num),hB,hc,?_⟩
  intro ρ lam hp hu hl v hv N
  have hu' : ρ < 1 := (hu.trans_le (min_le_left _ _)).trans (by norm_num)
  have hl' : |lam+1| < 1/2 := hl.trans_le (min_le_left _ _)
  have he := hE ρ lam hp hu' hl'.le v hv
  have ht := (ht lam hl' _ hv.1).2.2.2.2.2 ρ hp hu'
  have ht' : 0 < v.core.T e a lam ρ := (mul_pos hb (pow_pos hp _)).trans_le ht
  have hsmall : 2*(B*ρ^(K₀ a)) ≤ c*(ρ^e.g*v.core.T e a lam ρ) := by
    apply small_power (hg.gap_lt ha) hp hu'.le hc hB
      (hu.le.trans (min_le_of_right_le (min_le_right _ _)))
    rw [show 2*e.g+4*e.ℓ+4 = e.g+(e.g+4*e.ℓ+4) by omega,pow_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg hp.le _)
  obtain ⟨i,hi,hq⟩ := hs ρ lam hp hu'.le (hl.trans_le (min_le_of_right_le (min_le_left _ _)))
    v.core hv.1 ht'
  have hk : i+1 ≤ K₀ a := by have := hg.gap_lt ha;omega
  have hu := he.1 (i+1) (by omega) hk
  rw [Nat.add_sub_cancel] at hu
  have hn : |v.high a e lam (i+1)| ≤ N := coeff_le_norm _ _
  have hsum : c * (ρ^e.g * v.core.T e a lam ρ) ≤ N+B*ρ^(K₀ a) := by
    refine hq.trans ?_
    rw [abs_le] at hu hn ⊢
    constructor <;> linarith
  have he' : B*ρ^(K₀ a) ≤ N := by linarith
  refine ⟨he,(mul_pos hB (pow_pos hp _)).trans_le he',?_,he'⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith

end CriticalFeedback.Reflection
