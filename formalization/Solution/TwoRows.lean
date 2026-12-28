module

public import Solution.TwoInduction
public import Solution.Reciprocal

/-! # Two outputs, with no restriction on the frame -/

public section
noncomputable section
open Polynomial Matrix

namespace CriticalFeedback.Two
variable {p : ℕ} {L : RPoly → RPoly}

theorem Operator.first_degree (h : Operator (p+1) L) (j : ℕ) (hj : j ≤ p+1) :
    (X^j - C (L (X^(p+1))).leadingCoeff⁻¹ * X * L (X^j)).natDegree ≤ p := by
  rw [mul_assoc]
  by_cases hz : j = 0
  · simp [hz,h.2.2.1]
  obtain ⟨hne,hdeg⟩ := h.2.2.2 j (by omega) hj
  have hb : (X^j - C (L (X^(p+1))).leadingCoeff⁻¹ * (X * L (X^j))).natDegree ≤ j := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_X_pow _).le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_X_mul hne,hdeg];omega))
  rcases Nat.eq_or_lt_of_le hj with rfl|hlt
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases he : n = p+1
    · have hc : (L (X^(p+1))).coeff p = (L (X^(p+1))).leadingCoeff := by
        rw [leadingCoeff,hdeg,Nat.add_sub_cancel]
      rw [he,coeff_sub,coeff_X_pow_self,coeff_C_mul,coeff_X_mul,hc,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hne),sub_self]
    exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega))
  · exact hb.trans (by omega)

theorem Operator.row_degree (h : Operator (p+1) L) : entriesLE p (rows p L) := by
  intro i j
  have hd : j.val ≤ p+1 := by omega
  have hs : (X - 1 : RPoly).natDegree = 1 := by rw [← C_1,natDegree_X_sub_C]
  simp only [rows,of_apply,natDegree_comp,hs,mul_one]
  split
  · exact h.first_degree _ hd
  · simpa using h.1 (X^j.val) (by rw [natDegree_X_pow]; exact hd)

theorem Operator.row_eval (h : Operator (p+1) L) (Y : BasisMat ℝ 2 p)
    (i j : Fin 2) :
    (rows p L * Y.map C) i j =
      (if i = 0 then column Y j - C (L (X^(p+1))).leadingCoeff⁻¹ * X * L (column Y j)
        else L (column Y j)).comp (X-1) := by
  let S := compRingHom (X-1 : RPoly)
  rw [Matrix.mul_apply,h.column_formula Y (by omega)]
  have he : column Y j = ∑ k, C (Y k j) * X^k.val := by
    simp only [column,C_mul_X_pow_eq_monomial]
  rw [he]
  split
  · next hi =>
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    change _ = S _
    rw [_root_.map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [rows,of_apply,hi,ite_true,Matrix.map_apply]
    rw [show C (Y k j) * X ^ k.val -
        C (L (X ^ (p+1))).leadingCoeff⁻¹ * X * (C (Y k j) * L (X ^ k.val)) =
        (X ^ k.val - C (L (X ^ (p+1))).leadingCoeff⁻¹ * X * L (X ^ k.val)) * C (Y k j)
        from by ring,_root_.map_mul]
    exact congrArg (fun w => _ * w) (show C (Y k j) = S (C (Y k j)) from C_comp.symm)
  · next hi =>
    change _ = S _
    rw [_root_.map_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [rows,of_apply,hi,ite_false,Matrix.map_apply]
    rw [mul_comm (C _),_root_.map_mul]
    exact congrArg (fun w => _ * w) (show C (Y k j) = S (C (Y k j)) from C_comp.symm)

theorem Operator.row_det (h : Operator (p+1) L) (Y : BasisMat ℝ 2 p) :
    planeDet (rows p L) Y = (bracket L (column Y 0) (column Y 1)).comp (X-1) := by
  rw [planeDet,det_fin_two,h.row_eval,h.row_eval,h.row_eval,h.row_eval,
    ← mul_comp, ← mul_comp, ← sub_comp]
  congr 1
  simp only [bracket,ite_true,one_ne_zero,ite_false]
  ring

theorem rowConversion : RowConversion := by
  intro p _ _ L hw
  refine ⟨⟨hw.1.row_degree,?_⟩,hw.1.row_det⟩
  intro Y hy c hc
  have hi := (frame_iff_pair (by omega : 0 < 2+p)).mp hy
  have ha : Data (p+1) (p+1) (fun _ : Fin 1 => 1) (column Y 0) (column Y 1) := by
    have hb (j) := column_degree Y j (by omega)
    refine ⟨by omega,le_rfl,by have := hb 0; omega,by have := hb 1;omega,hi,?_,by simp⟩
    exact fun he => one_ne_zero (congrFun he 0)
  have he := hw.2 _ _ _ _ ha c
  rw [hw.1.row_det] at hc
  have ht := congrArg (fun f : RPoly => f.comp (1 + X)) hc
  rw [comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_left,comp_X,
    mul_comp,C_comp,pow_comp,X_comp] at ht
  apply he
  simpa only [alternating,Fin.sum_univ_one,one_mul] using ht

theorem power_target (p : ℕ) : Target (p+1) ((1+X)^(2*p)) := by
  constructor
  · have he : (1+X : RPoly).natDegree = 1 := by rw [add_comm,← C_1,natDegree_X_add_C]
    rw [natDegree_pow,he]
    omega
  · intro z hz
    rw [eval₂_pow,eval₂_add,eval₂_one,eval₂_X] at hz
    have he : z = -1 := eq_neg_of_add_eq_zero_right (eq_zero_of_pow_eq_zero hz)
    simp [he]

theorem twoChannel : TwoChannel := by
  intro p hp hn
  have h2 : p ≠ 1 := by
    rintro rfl
    exact hn ⟨1,rfl⟩
  obtain ⟨L,hL⟩ := tupleExclusion (p+1) ⟨by omega,hn⟩ _ (power_target p) 1 le_rfl
  exact ⟨rows p L,(rowConversion p hp hn L hL).1⟩

theorem two_margin (hp : 0 < p) (hn : ¬ ∃ k : ℕ, p+1 = 2^k) :
    BothOrders 2 p (by decide) hp := by
  obtain ⟨V,hV⟩ := twoChannel p hp hn
  have h := transfer 2 p (by decide) hp V hV
  exact ⟨h,h.swap⟩

end CriticalFeedback.Two
