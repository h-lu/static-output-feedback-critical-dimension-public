module

public import Solution.CombinedGrades

/-! # Interpolation of the corrected form and convergence at the outside point -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n a : ℕ} {y : ℕ → Vec n} {Y : Vec n}

@[expose] def evalNorm (t : ℝ) (Y : Vec n) :=
  Real.sqrt (∑ i, ((Y i).eval t)^2)

theorem evalNorm_nonneg (t : ℝ) (Y : Vec n) : 0 ≤ evalNorm t Y := Real.sqrt_nonneg _

theorem evalNorm_sq (t : ℝ) (Y : Vec n) : evalNorm t Y ^ 2 = ∑ i, ((Y i).eval t)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem evalNorm_scale (t : ℝ) (Y : Vec n) (p : RPoly) :
    evalNorm t (scaleV p Y) = |p.eval t| * evalNorm t Y := by
  apply (sq_eq_sq₀ (evalNorm_nonneg _ _) (mul_nonneg (abs_nonneg _) (evalNorm_nonneg _ _))).mp
  simp only [evalNorm_sq,scaleV,eval_mul,mul_pow,sq_abs,mul_sum]

theorem vlim.evalNorm (h : vlim a y Y) (t : ℝ) :
    Tendsto (fun i => Dilation.evalNorm t (y i)) atTop (𝓝 (Dilation.evalNorm t Y)) :=
  (tendsto_finsetSum _ fun j _ => ((h j).at_point _).pow 2).sqrt

namespace Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)} {w : Fin (ell d) → ℝ}

theorem second.interpolant_node (h : second d γ false z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (r : Fin (ell d)) (i j : Fin (layout d).n) :
    (interpolant d γ z i j).eval (w r) = (weightP d).eval (w r) *
      (variation z.v.R z.v.S i j).eval (w r) / (Q d).eval (w r) := by
  have he : (interpolant d γ z i j).eval (w r) = (combined d γ z i j).eval (w r) := by
    unfold interpolant
    split
    · simp [scaleM,hw.2]
    rfl
  obtain ⟨_,_,_,_,_,hv,_⟩ := reducedForms d hd hm _ _ h
  rw [he,eq_div_iff (hw.Q_ne hd hm r),hv,combined]
  simp only [Matrix.add_apply,scaleM,Matrix.map_apply,eval_add,eval_mul,eval_C,hw.2,
    zero_mul,zero_add]
  linear_combination -γ * (z.J₀ i j).eval (w r) * hw.formula hd hm r

theorem family_interpolant (hd : d.valid) (hm : d.moving) {x : ℕ → Family d}
    {U : Vec (layout d).n} (hu : vlim (layout d).h (fun i => (x i).z.v.U) U) :
    ∃ A, mlim (ell d) (fun i => interpolant d (x i).γ (x i).z) A := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  let V := variation (part 0 U) (part 1 U)
  have hv := (hu.part 0).variation (hu.part 1)
  refine interpolate_form (a := fun i j r => (weightP d).eval (w r) *
    (V i j).eval (w r) / (Q d).eval (w r)) hw.1 (fun i => (x i).lim.interpolant_grade hd hm) ?_
  intro i j r
  exact ((((hv i j).at_point (w r)).const_mul _).div_const _).congr'
    (Eventually.of_forall fun k => ((x k).lim.interpolant_node hd hm hw r i j).symm)

theorem family_compact (hd : d.valid) (hm : d.moving) (x : ℕ → Family d) :
    ∃ (φ : ℕ → ℕ), ∃ U A, StrictMono φ ∧
      vlim (layout d).h (fun i => (x (φ i)).z.v.U) U ∧
      mlim (ell d) (fun i => interpolant d (x (φ i)).γ (x (φ i)).z) A := by
  obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (x i).lim.Ugrade)
    (fun i => (endpoints d hd hm _ _ _ (x i).lim).1)
  obtain ⟨A,ha⟩ := family_interpolant (x := x ∘ φ) hd hm hu
  exact ⟨φ,U,A,hφ,hu,ha⟩

theorem combined_bounds (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      normM (interpolant d γ z) + evalNorm (starNode d) (insertV (interpolant d γ z) z.v.Astar) ≤ B := by
  obtain ⟨R,hR,hr⟩ := A_bound hd hm
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨B,hb,h⟩ := compact_bound (fun x : Family d =>
    normM (interpolant d x.γ x.z) +
      evalNorm (starNode d) (insertV (interpolant d x.γ x.z) x.z.v.Astar)) (by
    intro x
    obtain ⟨φ,U,A,hφ,_,ha⟩ := family_compact hd hm x
    obtain ⟨ψ,Y,hψ,hy⟩ := normV_compact hR (fun i =>
      ((x (φ i)).lim.row_hyp hd hm hw (atA _)).gy) (fun i => hr _ _ (x _).lim)
    have ht := ha.along hψ
    exact ⟨_,_,hφ.comp hψ,ht.norm.add ((ht.insert (hy.deriv (nA (layout d)))).evalNorm _)⟩)
  refine ⟨B,hb,?_⟩
  intro γ z hz
  obtain ⟨b,c,e,hc⟩ := hz.columns hd hm
  exact h ⟨γ,z,b,c,e,hz,hc⟩

end Move
end CriticalFeedback.Dilation

