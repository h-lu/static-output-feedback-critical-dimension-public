module

public import Solution.MovingQuotients

/-! # Both positive weight formulas and the leading moment -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ}

theorem nodes.deriv (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    (derivative (E d)).eval (w i) ≠ 0 :=
  nodal_deriv_ne (node_degrees hd hm).1 (node_degrees hd hm).2.1 h.1 h.2 i

theorem Q_nonzero (hd : d.valid) (hm : d.moving) {z : ℝ} (he : (E d).eval z = 0)
    (hn : (derivative (E d)).eval z ≠ 0) : (Q d).eval z ≠ 0 := by
  have hh := (node_range hd hm).2 z he
  suffices pVal d z ≠ 0 from (fun h => this (by rw [pVal,h,zero_div]))
  split at hh
  next ho =>
    rw [direct_quotient hd hm ho he hn]
    exact div_ne_zero (by linarith [hh.1]) (by positivity)
  next ho =>
    rw [mixed_quotient hd hm ho he]
    exact div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by
      exact_mod_cast show d.L ≠ 0 by have := hd.L_four;omega)

theorem nodes.Q_ne (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    (Q d).eval (w i) ≠ 0 := Q_nonzero hd hm (h.2 i) (h.deriv hd hm i)

theorem nodeRule : NodeRule := by
  intro d hd hm
  obtain ⟨hE,hD,hQ⟩ := node_degrees hd hm
  obtain ⟨hex,hr⟩ := node_range hd hm
  refine ⟨hE,hD,hQ,hex,?_,fun w hw => ⟨?_,?_⟩⟩
  · unfold weightP starNode
    split <;> norm_num
  · intro i
    have hz := hw.2 i
    have hn := hw.deriv hd hm i
    have hh := hr _ hz
    have ht := κ_identity hd hm hz hn
    dsimp only
    by_cases ho : d.e = 1
    · rw [ite_eq_left ho] at hh ⊢
      have he := direct_quotient hd hm ho hz hn
      refine ⟨hh.2,hn,?_,?_,ht,hh.1,he⟩
      · rw [he];exact div_pos (by linarith [hh.1]) (by positivity)
      rw [weightP,ite_eq_left ho,eval_add,eval_X,eval_ofNat]
      linarith [hh.1]
    rw [ite_eq_right ho] at hh ⊢
    have he := mixed_quotient hd hm ho hz
    refine ⟨by linarith,hn,?_,?_,ht,hh,he⟩
    · rw [he]
      exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (by exact_mod_cast show 0 < d.L by have := hd.L_four;omega)
    rw [weightP,ite_eq_right ho,eval_sub,eval_mul,eval_neg,eval_one,eval_X,eval_ofNat]
    linarith
  intro T hT
  exact nodal_product_sum hE hD hw.1 hw.2 (hw.Q_ne hd hm)
    (hT.trans_lt (by have := ell_ge hd;omega))

end CriticalFeedback.Dilation.Move
