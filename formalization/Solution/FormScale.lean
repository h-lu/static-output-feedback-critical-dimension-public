module

public import Solution.OddScale

/-! # Recovering the scaled first form and the unscaled second form by interpolation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {x : ℕ → Family d} {w : Fin (ell d) → ℝ}

@[expose] def Family.scaledJ (y : Family d) := scaleM (C y.γ) y.z.J₀
@[expose] def Family.scaledS (y : Family d) := scaleV (C y.γ) y.z.v.S

theorem Family.scaledJ_eval (y : Family d) (hd : d.valid) (hm : d.moving)
    (i j : Fin (layout d).n) (t : ℝ) (ht : (E d).eval t ≠ 0) :
    (y.scaledJ i j).eval t = -2 * (wedge y.z.v.R y.scaledS i j).eval t / (E d).eval t := by
  have he := congrArg (fun A => (A i j).eval t)
    (reducedForms d hd hm _ _ y.lim).2.2.2.2.1
  rw [eq_div_iff ht]
  simp only [scaledJ,scaledS,scaleM,Matrix.map_apply,wedge,Matrix.of_apply,scaleV,
    eval_mul,eval_C,eval_sub] at he ⊢
  linear_combination y.γ * he

theorem Family.W_eval (y : Family d) (hd : d.valid) (hm : d.moving) (hw : nodes d w)
    (i j : Fin (layout d).n) (r : Fin (ell d)) :
    (y.z.W₁ i j).eval (w r) =
      ((variation y.z.v.R y.z.v.S i j).eval (w r) -
        (K d).eval (w r) * (y.scaledJ i j).eval (w r)) / (Q d).eval (w r) := by
  have he := congrArg (fun A => (A i j).eval (w r))
    (reducedForms d hd hm _ _ y.lim).2.2.2.2.2.1
  rw [eq_div_iff (hw.Q_ne hd hm r)]
  simp only [scaledJ,scaleM,Matrix.map_apply,Matrix.add_apply,eval_mul,eval_add,eval_C,
    hw.2,zero_mul,zero_add] at he ⊢
  linear_combination -he

theorem scale_form_limits (hd : d.valid) (hm : d.moving)
    {U S : Vec (layout d).n} (hu : vlim (layout d).h (fun i => (x i).z.v.U) U)
    (hs : vlim (layout d).H' (fun i => (x i).scaledS) S) :
    ∃ J W : Form (layout d).n, mlim (ell d) (fun i => (x i).scaledJ) J ∧
      mlim (ell d) (fun i => (x i).z.W₁) W := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  have hi : Function.Injective (fun i => -w i) := fun _ _ h => hw.1 (neg_injective h)
  have he (i) : (E d).eval (-w i) ≠ 0 := hw.E_off hd hm fun j =>
    ((hw.negative hd hm j).trans (neg_pos.mpr (hw.negative hd hm i))).ne'
  have hJ : ∃ J, mlim (ell d) (fun i => (x i).scaledJ) J := by
    apply interpolate_form (a := fun i j r =>
      -2 * (wedge (part 0 U) S i j).eval (-w r) / (E d).eval (-w r)) hi
      (fun i => ((x i).lim.JW_low hd hm).1.scale _)
    intro i j r
    exact (((((hu.part 0).wedge hs i j).at_point _).const_mul _).div_const _).congr'
      (Eventually.of_forall fun k => ((x k).scaledJ_eval hd hm i j _ (he r)).symm)
  obtain ⟨J,hj⟩ := hJ
  have hv := (hu.part 0).variation (hu.part 1)
  have hW : ∃ W, mlim (ell d) (fun i => (x i).z.W₁) W := by
    apply interpolate_form (a := fun i j r =>
      ((variation (part 0 U) (part 1 U) i j).eval (w r) -
        (K d).eval (w r) * (J i j).eval (w r)) / (Q d).eval (w r)) hw.1
      (fun i => ((x i).lim.JW_low hd hm).2)
    intro i j r
    exact ((((hv i j).at_point _).sub (((hj i j).at_point _).const_mul _)).div_const _).congr'
      (Eventually.of_forall fun k => ((x k).W_eval hd hm hw i j r).symm)
  exact ⟨J,hW.choose,hj,hW.choose_spec⟩

theorem scale_form_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d,
      |y.γ| * normM y.z.J₀ ≤ B ∧ normM y.z.W₁ ≤ B := by
  obtain ⟨A,hA,ha⟩ := S_bound hd hm
  obtain ⟨B,hB,h⟩ := compact_bound (fun y : Family d => normM y.scaledJ + normM y.z.W₁) (by
    intro x
    obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (x i).lim.Ugrade)
      (fun i => (endpoints d hd hm _ _ _ (x i).lim).1)
    obtain ⟨ψ,S,hψ,hs⟩ := normV_compact hA (u := fun i => (x (φ i)).scaledS) (fun i =>
      (endpoints d hd hm _ _ _ (x _).lim).2.2.1.scale _) (by
        intro i
        rw [Family.scaledS,normV_scale]
        exact ha _)
    obtain ⟨J,W,hj,hw⟩ := scale_form_limits (x := x ∘ φ ∘ ψ) hd hm (hu.along hψ) hs
    exact ⟨_,_,hφ.comp hψ,hj.norm.add hw.norm⟩)
  refine ⟨B,hB,fun y => ?_⟩
  have he := h y
  rw [← normM_scale]
  exact ⟨(le_add_of_nonneg_right (normM_nonneg _)).trans he,
    (le_add_of_nonneg_left (normM_nonneg _)).trans he⟩

end CriticalFeedback.Dilation.Move
