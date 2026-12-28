module

public import Solution.DegreeErrors

/-! # The exact minimum for monic polynomials of odd degree -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem astar_bounds (j : ℕ) : 5/2 < alphaStar ∧ alphaStar < Astar j := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  have hb : 5/2 < alphaStar := by unfold alphaStar;nlinarith
  have he : alphaStar*(3-alphaStar) = 1 := by unfold alphaStar;nlinarith
  refine ⟨hb,?_⟩
  induction j with
  | zero =>
    norm_num [Astar,S,alphaStar]
    nlinarith
  | succ j ih =>
    have hu : 0 < (S j).eval 3 := (S_three _).1
    have hv : 0 < (S (j+1)).eval 3 := (S_three _).1
    unfold Astar at ih ⊢
    rw [show S (j+1+1) = X*S (j+1) - S j from rfl,eval_sub,eval_mul,eval_X,lt_div_iff₀ hv]
    have hc : alphaStar < 3 := by unfold alphaStar;nlinarith
    have hx := mul_lt_mul_of_pos_left ((lt_div_iff₀ hu).mp ih) (sub_pos.mpr hc)
    rw [← mul_assoc,mul_comm (3-alphaStar),he] at hx
    linarith

theorem minimizer_eq (j : ℕ) : X * minimizer j = hat (j+1) - C (Astar j)*hat j := by
  have h : X ∣ hat (j+1) - C (Astar j)*hat j := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,hat,hat,eval_comp,eval_comp]
    simp [Astar,(S_three j).1.ne']
  obtain ⟨p,hp⟩ := h
  rw [minimizer,hp,mul_divByMonic_cancel_left _ monic_X]

theorem minimizer_shape (j : ℕ) :
    (minimizer j).Monic ∧ (minimizer j).natDegree = 2*j+1 ∧
    negArg (minimizer j) = -minimizer j := by
  have ht : (C (Astar j)*hat j).natDegree < (hat (j+1)).natDegree := by
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [hat_degree,hat_degree];omega
  have hm := (hat_monic (j+1)).sub_of_left (degree_lt_degree ht)
  rw [← minimizer_eq] at hm
  have hn := right_ne_zero_of_mul hm.ne_zero
  refine ⟨?_,?_,?_⟩
  · simpa only [Monic,leadingCoeff_mul,leadingCoeff_X,one_mul] using hm
  · have hd := natDegree_sub_eq_left_of_natDegree_lt ht
    rw [← minimizer_eq,natDegree_X_mul hn,hat_degree] at hd
    omega
  apply mul_left_cancel₀ (show (-X : RPoly) ≠ 0 from neg_ne_zero.mpr X_ne_zero)
  rw [neg_mul_neg,minimizer_eq]
  simpa only [negArg_mul,negArg_X,negArg_sub,negArg_C,negArg_hat]
    using congrArg negArg (minimizer_eq j)

theorem meet_reflect (f : RPoly) : meet (negArg f) = meet f := by
  rw [meet,meet,negArg_parts,evenPart_sub,evenPart_sqSub,evenPart_X_sqSub,sub_zero]

theorem minimizer_pair {j : ℕ} {f : RPoly} (hf : f.natDegree ≤ 2*j+1) :
    meet (f * negArg (minimizer j)) = Astar j * f.coeff (2*j+1) := by
  have hm := (minimizer_shape j).2.2
  have he : meet (sqSub (evenPart f)*negArg (minimizer j)) = 0 := by
    have h := meet_reflect (sqSub (evenPart f)*negArg (minimizer j))
    rw [negArg_mul,negArg_sqSub,negArg_negArg,hm,mul_neg,meet_neg] at h
    rw [hm,mul_neg,meet_neg]
    linarith
  have hd : (sqSub (oddPart f)).natDegree ≤ 2*j := by
    rw [sqSub_degree];have := oddPart_degree f;omega
  conv_lhs => arg 1;lhs;rw [parts_eq f]
  rw [add_mul,meet_add,he,zero_add,hm,mul_neg,mul_comm X, mul_assoc,minimizer_eq,mul_sub,
    meet_neg,meet_sub,meet_hat (hd.trans (by omega)),coeff_eq_zero_of_natDegree_lt (hd.trans_lt
      (by omega : 2*j < 2*(j+1))),mul_left_comm,meet_scale,meet_hat hd,
    ← coeff_evenPart,evenPart_sqSub,coeff_oddPart,zero_sub,neg_neg]

theorem normMinimum : NormMinimum := by
  intro j
  obtain ⟨hm,hd,_⟩ := minimizer_shape j
  have he : meetSq (minimizer j) = Astar j := by
    rw [meetSq,minimizer_pair hd.le,← hd,hm.coeff_natDegree,mul_one]
  refine ⟨(astar_bounds j).1,(astar_bounds j).2,hm,hd,he,?_⟩
  intro T ht hT
  have hp := meetSq_nonneg (T-minimizer j)
  have hh : meet (T * negArg (minimizer j)) = Astar j := by
    rw [minimizer_pair hT.le,← hT,ht.coeff_natDegree,mul_one]
  have hk : meet (minimizer j * negArg T) = Astar j := by
    rw [← meet_reflect,negArg_mul,negArg_negArg,mul_comm,hh]
  unfold meetSq at hp he ⊢
  rw [negArg_sub,sub_mul,mul_sub,mul_sub,meet_sub,meet_sub,meet_sub,hh,hk,he] at hp
  linarith

end CriticalFeedback.Reflection
