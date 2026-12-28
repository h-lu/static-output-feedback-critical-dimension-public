module

public import Solution.NodeControl

/-! # The odd part has size at most a constant divided by the displacement -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {x : ℕ → Family d} {w : Fin (ell d) → ℝ}

theorem Family.normalized_node (y : Family d) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (i : Fin (ell d)) (j : Fin (layout d).n) :
    (nodeFactor d (w i) * y.main.eval (w i)) *
      ((unitRow y.z.v.S j).eval (w i))^2 =
      (C (normV y.z.v.S ^ 2)⁻¹ * y.small).eval (w i) * ((y.z.v.R j).eval (w i))^2 ∨
      y.main.eval (w i) = 0 := by
  by_cases hn : y.main.eval (w i) = 0
  · exact Or.inr hn
  left
  apply mul_left_cancel₀ hn
  have he := congrArg (fun a : ℝ => a^2) (y.node_line hd hm hw i j)
  have hs : (if d.e = 1 then (1:ℝ) else -1)^2 = 1 := by split <;> norm_num
  simp only [mul_pow,hs,one_mul] at he
  rw [unitRow,scaleV,eval_mul,eval_C,mul_pow,eval_mul,eval_C,inv_pow]
  linear_combination
    nodeFactor d (w i) * (normV y.z.v.S ^ 2)⁻¹ * he -
    (normV y.z.v.S ^ 2)⁻¹ * ((y.z.v.R j).eval (w i))^2 * y.product hd hm hw i

theorem large_S_limits (hd : d.valid) (hm : d.moving)
    (ht : Tendsto (fun i => |(x i).γ| * normV (x i).z.v.S) atTop atTop)
    (t : ℝ) :
    Tendsto (fun i => (x i).main.eval t) atTop (𝓝 ((Q d).eval t)) ∧
    Tendsto (fun i => (C (normV (x i).z.v.S ^ 2)⁻¹ * (x i).small).eval t) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := outsideNodes d hd hm
  obtain ⟨A,hA,ha⟩ := parity_bound hd hm
  have hf : Tendsto x atTop (far d) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_atTop_mono _ (ht.atTop_div_const hA)
    intro i
    exact (div_le_iff₀ hA).mpr (mul_le_mul_of_nonneg_left (ha _ _ (x i).lim).2.1 (abs_nonneg _))
  refine ⟨((main_limit hd hm).eval_at t).comp hf,?_⟩
  have hg (i) := (x i).small_grade.scale (normV (x i).z.v.S ^ 2)⁻¹
  have hn : Tendsto (fun i => coeffNorm (C (normV (x i).z.v.S ^ 2)⁻¹ * (x i).small))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_div_atTop B)
      (Eventually.of_forall fun i => coeffNorm_nonneg _)
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    have hs := (x i).lim.S_pos hd hm
    have he : |(x i).γ| * coeffNorm (x i).small ≤ B * normV (x i).z.v.S :=
      (h _ _ (x i).lim _ _ _ (x i).col).2
    rw [coeffNorm_scale,abs_inv,abs_of_pos (sq_pos_of_pos hs),le_div_iff₀ hi]
    field_simp
    linarith
  simpa only [eval_zero] using (converge_of_norm_zero hg hn).at_point t

theorem large_S_impossible (hd : d.valid) (hm : d.moving)
    (ht : Tendsto (fun i => |(x i).γ| * normV (x i).z.v.S) atTop atTop)
    {U S : Vec (layout d).n}
    (hu : vlim (layout d).h (fun i => (x i).z.v.U) U)
    (hs : vlim (layout d).H' (fun i => unitRow (x i).z.v.S) S) : S = 0 := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨_,hH,hy,_⟩ := gradeTable d hd hm
  funext j
  apply ((hs.grade j).mono (by omega : ((layout d).H':ℤ) ≤ (ell d:ℤ)-1)).eval_zero hw.1
  intro i
  obtain ⟨hmn,hsm⟩ := large_S_limits hd hm ht (w i)
  have h₁ := (hmn.const_mul (nodeFactor d (w i))).mul (((hs j).at_point (w i)).pow 2)
  have h₂ := hsm.mul (((hu.part 0 j).at_point (w i)).pow 2)
  rw [zero_mul] at h₂
  have hq := hw.Q_ne hd hm i
  apply sq_eq_zero_iff.mp
  apply (mul_eq_zero.mp (tendsto_nhds_unique (h₁.congr' _) h₂)).resolve_left
    (mul_ne_zero (hw.factor_ne hd hm i) hq)
  filter_upwards [hmn.eventually_ne hq] with k hk
  exact ((x k).normalized_node hd hm hw i j).resolve_right hk

theorem S_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d, |y.γ| * normV y.z.v.S ≤ B := by
  apply uniform_bound
  intro x hp hi
  have ht : Tendsto (fun i => |(x i).γ| * normV (x i).z.v.S) atTop atTop := by
    simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hi,Eventually.of_forall fun i => inv_pos.mpr (hp i)⟩)
  obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (x i).lim.Ugrade)
    (fun i => (endpoints d hd hm _ _ _ (x i).lim).1)
  obtain ⟨ψ,S,hψ,hs,hn⟩ := compact_unit (fun i =>
    (endpoints d hd hm _ _ _ (x (φ i)).lim).2.2.1) (fun i => (x _).lim.S_pos hd hm)
  have hz := large_S_impossible (x := x ∘ φ ∘ ψ) hd hm
    (ht.comp (hφ.comp hψ).tendsto_atTop) (hu.along hψ) hs
  rw [hz,normV_zero] at hn
  exact zero_ne_one hn

end CriticalFeedback.Dilation.Move
