module

public import Solution.MomentFunction

/-! # An interpolation rule with no zero weights -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {M : Moments ℝ a} {y χ : Weights a} {ρ : ℝ}

theorem exists_rule (M : Moments ℝ a) (hy : Function.Injective y) (hp : ∀ i, 0 < y i) :
    ∃ χ, Rule a M y χ := by
  let B := Lagrange.basis univ y
  let k := 40*d a+1
  have hB (i) : (B i).coeff k ≠ 0 := by
    have ht : (B i).natDegree = k := by
      rw [show B i = _ from rfl,Lagrange.natDegree_basis hy.injOn (mem_univ _),
        card_univ,Fintype.card_fin,J];rfl
    rw [← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero hy.injOn (mem_univ _))
  let forbidden i := -applyMom a M (B i) / (B i).coeff k
  obtain ⟨t,ht⟩ := (Set.finite_range forbidden).exists_notMem
  refine ⟨fun i => applyMom a M (B i) + t * (B i).coeff k,hy,fun i => ⟨hp i,?_⟩,?_⟩
  · intro h
    exact ht ⟨i,(eq_div_iff (hB i) |>.mpr (by linarith)).symm⟩
  intro q hq
  have h : grade ((J a:ℤ)-1) q := .inr (by unfold J;omega)
  have hq' : q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq)
  calc
    applyMom a M q = momMap a M q + t*q.coeff k := by rw [hq',mul_zero,add_zero];rfl
    _ = _ := by
      conv_lhs => rw [h.interpolate hy,Lagrange.interpolate_apply,map_sum,finsetSum_coeff,mul_sum,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change applyMom a M (C _ * B i) + _ = _
      rw [mom_scale,coeff_C_mul]
      unfold B
      ring

theorem Rule.valid (h : Rule a M y χ) (hr : 0 < ρ) : Valid a (nodes a y χ ρ) := by
  refine ⟨by unfold J;omega,fun i j he => h.1 (mul_left_cancel₀ hr.ne' (inv_injective he)),fun i => ?_⟩
  have hp := mul_pos hr (h.2.1 i).1
  exact ⟨inv_pos.mpr hp,mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp.ne')) (h.2.1 i).2⟩

theorem momentSpace : MomentSpace :=
  fun a _ => ⟨positive_open a,exists_positive a,fun M _ => exists_rule M,
    fun _ _ _ h _ => h.valid⟩

end CriticalFeedback.Reflection
