module

public import Solution.ReverseRecurrence

/-! # Real roots of the recurrence in the reciprocal square variable -/
public section
noncomputable section
open Polynomial Real Finset
namespace CriticalFeedback.Dilation

theorem reverseP_derivative (n : ℕ) :
    (1+4*X) * derivative (reverseP (n+1)) =
      C (2*((n:ℝ)+1)) * reverseP (n+1) - C ((n:ℝ)+2) * reverseP n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [reverseP]
  | one => norm_num [reverseP,derivative_mul];simp only [map_ofNat];ring
  | more n h g =>
    rw [show reverseP (n+2+1) = reverseP (n+2)+X*reverseP (n+1) by rw [reverseP],
      derivative_add,derivative_mul,derivative_X,one_mul,mul_add,mul_add,
      mul_left_comm _ X,g,h]
    rw [show reverseP (n+2) = reverseP (n+1)+X*reverseP n by rw [reverseP]]
    push_cast
    simp only [map_add,map_mul,map_one,map_ofNat]
    ring

theorem S_reverseP {y : ℝ} (hy : y ≠ 0) (n : ℕ) :
    (S n).eval y = y^n * (reverseP n).eval (-(1/y^2)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [reverseP,S]
  | one => simp [reverseP,S]
  | more n h g =>
    rw [S,reverseP,eval_sub,eval_mul,eval_X,g,h,eval_add,eval_mul,eval_X,
      pow_add,pow_succ]
    field_simp
    ring

variable {l : ℕ}
@[expose] def positiveNode (i : Fin l) := gaussNode (n := 2*l) ⟨i.val,by omega⟩

theorem positiveNode_inj : Function.Injective (positiveNode (l := l)) := by
  intro i j h
  have he : (⟨i.val,by omega⟩ : Fin (2*l)) = ⟨j.val,by omega⟩ := gaussNode_strict.injective h
  exact Fin.ext (congrArg (fun k : Fin (2*l) => k.val) he)

theorem positiveNode_between (i : Fin l) : 0 < positiveNode i ∧ positiveNode i < 2 := by
  let j : Fin (2*l) := ⟨i.val,by omega⟩
  refine ⟨?_,(gaussNode_inside j).2⟩
  have ha := (nodeAngle_bounds j).1
  have hb : nodeAngle j < π/2 := by
    have ht : 2*((j.val:ℝ)+1) < ((2*l:ℕ):ℝ)+1 := by
      exact_mod_cast show 2*(j.val+1) < 2*l+1 by unfold j;simp
    rw [nodeAngle,div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_right ht pi_pos]
  exact mul_pos (by norm_num : (0:ℝ)<2)
    (cos_pos_of_mem_Ioo (show nodeAngle j ∈ Set.Ioo _ _ from ⟨by linarith [pi_pos],hb⟩))

@[expose] def reverseNode (i : Fin l) := -(1/(positiveNode i)^2)

theorem reverseNode_inj : Function.Injective (reverseNode (l := l)) := by
  intro i j he
  simp only [reverseNode,neg_inj,one_div,inv_inj] at he
  exact positiveNode_inj ((sq_eq_sq₀ (positiveNode_between i).1.le
    (positiveNode_between j).1.le).mp he)

theorem reverseNode_lt (i : Fin l) : reverseNode i < -1/4 := by
  obtain ⟨ha,hb⟩ := positiveNode_between i
  rw [reverseNode,neg_div,neg_lt_neg_iff,div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem reverseNode_zero (i : Fin l) : (reverseP (2*l)).eval (reverseNode i) = 0 := by
  have hs : (S (2*l)).eval (positiveNode i) = 0 := gaussNode_zero _
  have hy := (positiveNode_between i).1.ne'
  rw [S_reverseP hy] at hs
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hy)

theorem reverseP_at_root {n : ℕ} {z : ℝ} (hz : (reverseP (n+1)).eval z = 0) :
    (derivative (reverseP (n+1))).eval z ≠ 0 ∧
      (reverseP n).eval z / (derivative (reverseP (n+1))).eval z =
        -(1+4*z)/((n:ℝ)+2) := by
  have he := congrArg (Polynomial.eval z) (reverseP_derivative n)
  simp only [eval_mul,eval_add,eval_sub,eval_one,eval_ofNat,eval_X,eval_C,hz,mul_zero,
    zero_sub] at he
  have hp : (reverseP n).eval z ≠ 0 := by
    intro h
    obtain ⟨A,B,hB⟩ := reverseP_coprime n
    have ht := congrArg (Polynomial.eval z) hB
    simp [hz,h] at ht
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have hd : (derivative (reverseP (n+1))).eval z ≠ 0 := by
    intro h
    rw [h,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at he
    exact mul_ne_zero hn hp he
  exact ⟨hd,(div_eq_div_iff hd hn).mpr (by linear_combination he)⟩

end CriticalFeedback.Dilation
