module

public import Solution.FarColumns

/-! # Uniform nodal estimates and the direction of the odd part -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ}

theorem nodes.factor_ne (hw : nodes d w) (hd : d.valid) (hm : d.moving)
    (i : Fin (ell d)) : nodeFactor d (w i) ≠ 0 := by
  unfold nodeFactor
  split
  · exact neg_ne_zero.mpr (hw.negative hd hm i).ne
  exact neg_ne_zero.mpr one_ne_zero

theorem nodes.far_estimate (hw : nodes d w) (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in far d, ∀ i,
      y.main.eval (w i) ≠ 0 ∧ (y.e.eval (w i))^2 ≤ B * |y.small.eval (w i)| := by
  let u (i) := |(Q d).eval (w i) / nodeFactor d (w i)|
  let B := (∑ i, u i) + 1
  have hu (i) : 0 ≤ u i := abs_nonneg _
  have hB : 0 < B := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hu i) zero_lt_one
  refine ⟨B,hB,eventually_all.mpr fun i => ?_⟩
  have hi : u i < B := (single_le_sum (fun j _ => hu j) (mem_univ i)).trans_lt
    (lt_add_one _)
  have h := (main_limit hd hm).eval_at (w i)
  filter_upwards [h.eventually_ne (hw.Q_ne hd hm i),
    (h.div_const (nodeFactor d (w i))).abs.eventually_lt_const hi] with y hn hy
  refine ⟨hn,?_⟩
  have he : (y.e.eval (w i))^2 = y.main.eval (w i)/nodeFactor d (w i) * y.small.eval (w i) := by
    rw [div_mul_eq_mul_div,y.product hd hm hw i,mul_div_cancel_left₀ _ (hw.factor_ne hd hm i)]
  rw [← abs_of_nonneg (sq_nonneg (y.e.eval (w i))),he,abs_mul]
  exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)

theorem nodeControl : NodeControl := by
  intro d hd hm
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨B,hB,h⟩ := hw.far_estimate hd hm
  obtain ⟨M,hM,ht⟩ := far_uniform h
  refine ⟨B,M,hB,hM,?_⟩
  intro γ z hg hz b c e hc u hu i
  let y : Family d := ⟨γ,z,b,c,e,hz,hc⟩
  obtain ⟨r,hr⟩ := hw.exhaust hd hm (hu.2 i)
  have hn := ht y hg r
  have he := y.node_line hd hm hu i
  rw [← hr] at hn
  dsimp only [y,Family.main,Family.small,smallPoly] at hn he ⊢
  split
  next ho =>
    simp only [ite_eq_left ho,one_mul] at hn he
    refine ⟨hn.1,hn.2,fun j => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hn.1,mul_comm]
    exact he j
  next ho =>
    simp only [ite_eq_right ho,neg_one_mul] at hn he
    refine ⟨hn.1,hn.2,fun j => ?_⟩
    rw [← neg_div,div_mul_eq_mul_div,eq_div_iff hn.1,mul_comm]
    exact he j

end CriticalFeedback.Dilation.Move
