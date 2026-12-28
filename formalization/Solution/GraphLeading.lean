module

public import Solution.GraphGap

/-! # The only full-degree contribution and the scalar graph equation -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {l : Block} {q c : ℝ} {G : Graph}

theorem graph_leading (hd : d.valid) (hr : 0 < l.r) (hi : l.i = d.a) (hq : q ≠ 0)
    (hg : graphData d l q c G) : G.w.coeff d.L = G.ξ := by
  obtain ⟨D,hD,hk,he⟩ := graph_gap hq hg
  have hn : exponentN d l = d.L + l.r := by rw [exponent_eq hd hg.1,hi];omega
  have hzero (j u : ℕ) (h : 0 < j+u) :
      (gapPoly (l.r-j-u) * D j u).coeff (d.L+l.r-1) = 0 := by
    have ht : (D j u).natDegree ≤ d.L := grade_nat.mp
      ((hk j u).mono (grade_le_L hd (by omega)))
    rw [gapPoly]
    split_ifs with hl
    · simp
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt natDegree_mul_le
    rw [P_degree]
    omega
  have ht := congrArg (fun f : RPoly => f.coeff (d.L+l.r-1)) he
  simp only [finsetSum_coeff] at ht
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),
    sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at ht
  · rw [hn,hD,tsub_zero,tsub_zero,gapPoly,gapPoly,ite_eq_right hr.ne',
      ite_eq_right (by omega),coeff_C_mul,P_top,mul_one] at ht
    rw [show d.L+l.r-1 = l.r-1+d.L by omega,
      P_product_top _ (hg.2.2.2.1.pivot_bound hd)] at ht
    exact ht
  · exact fun u _ hu => hzero _ _ (by omega)
  exact fun j _ hj => sum_eq_zero fun u _ => hzero _ _ (by omega)

theorem strict_loss (hd : d.valid) {x : ℤ} (hx : x ≠ 0) :
    0 < 2*x^2 - d.e*x := by
  have he := hd.2.2.1
  have ht : 0 < x*(2*x-d.e) := by
    rcases lt_or_gt_of_ne hx with h|h
    · exact mul_pos_of_neg_of_neg h (by omega)
    exact mul_pos h (by omega)
  linarith

theorem power_pair (j : ℕ) :
    t^(j+1) = pairValue (embed (gapPoly j)) (embed (P j)) := by
  rw [pair_eval,cover_embed,cover_embed]
  cases j with
  | zero => simp [P,gapPoly]
  | succ j =>
    rw [pow_succ _ (j+1),power_pull]
    simp only [gapPoly,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    linear_combination pullHom (P j) * inv_mul_cancel₀ t_ne

theorem graph_one (hq : q ≠ 0) (G : Graph) (c : ℝ) :
    pull G.w * liftedDet (bigH 1 q c G) = pairValue (embed G.w * G.b 0) (embed G.w) := by
  change pullHom G.w * _ = _
  rw [liftedDet,det_fin_one,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,mul_one,Matrix.map_apply,subst_cover,H_apply]
  simp only [Fin.val_zero,anti,zero_lt_one,↓reduceIte,twist_zero hq,lt_self_iff_false,
    false_and,sg,sign,pow_zero,map_one,one_mul,add_zero,pair_eval,map_mul,cover_embed]
  ring

end CriticalFeedback.Dilation
