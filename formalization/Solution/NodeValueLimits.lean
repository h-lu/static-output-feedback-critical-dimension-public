module

public import Solution.BadSequence

/-! # Values and regular parts at the nodes along a convergent sequence -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
variable {a J : ℕ} {e : Leading}

@[expose] def Leading.D (e : Leading) (a : ℕ) (lam : ℝ) := Dpoly a lam e.h e.k
@[expose] def Leading.Y (e : Leading) (a : ℕ) (lam : ℝ) := Ypoly a lam e.h e.k

theorem represented_values {Z : Three a} (he : represents a Z e) (lam v : ℝ) (j : Fin 3) :
    ∑ k, omega a v k * (baseRows a Z k j).eval (lam*v) =
      (e.D a lam).eval v * (e.P j).eval (lam*v) := by
  simp [Fin.sum_univ_two,omega,baseRows,he.2.1,he.2.2,Leading.D,Dpoly,dilate,eval_comp]
  ring

theorem eval_V (P : Row) {b : ℕ} (hp : rowBound b P) (lam v : ℝ) (j : Fin 3) :
    v * (V lam P j).eval v = cross (evalRow P v) (evalRow P (lam*v)) j := by
  obtain ⟨r,t,h⟩ := cross_component j
  have hh := congrArg (eval v) (v_bounds hp lam j).1
  rw [h] at hh
  rw [h]
  simpa only [moveRow,Function.comp_apply,evalRow,dilate,eval_sub,eval_mul,eval_comp,eval_X,eval_C] using hh

namespace BadSequence
variable {x : BadSequence a J}

theorem leading (x : BadSequence a J) : ∃ e, represents a x.Z₀ e :=
  leading_of_pair x.pair x.H₀_zero

theorem regular_limit (x : BadSequence a J) (r : Fin J) (k : Fin 2) (j : Fin 3) :
    Tendsto (fun i => regular a x.D x.lam (x.s i) (x.Y i) r k j) atTop
      (𝓝 ((baseRows a x.Z₀ k j).eval (x.D.z r))) := by
  have ht := tendsto_finsetSum (univ.erase r) fun u _ =>
    (x.pole_zero k j u).div_const (x.D.z r-x.D.z u)
  simp only [zero_div,sum_const_zero] at ht
  have he := ((x.base_limit k j).at_point (x.D.z r)).sub ht
  rw [sub_zero] at he
  exact he

theorem values_limit (x : BadSequence a J) (r : Fin J) (k : Fin 2) (j : Fin 3) :
    Tendsto (fun i => value (x.R i k j) (x.lam*x.D.z r)) atTop
      (𝓝 ((baseRows a x.Z₀ k j).eval (x.lam*x.D.z r))) := by
  have ht := tendsto_finsetSum univ fun u _ =>
    (x.pole_zero k j u).div_const (x.lam*x.D.z r-x.D.z u)
  simp only [zero_div,sum_const_zero] at ht
  have he := ((x.base_limit k j).at_point (x.lam*x.D.z r)).sub ht
  rw [sub_zero] at he
  exact he.congr' (Eventually.of_forall fun i => (rows_val
    (fun l => ((x.hd.neg x.hl.1 r).trans (x.hd.pos l)).ne) _ _ _ _ _).actual.symm)

theorem leading_L (he : represents a x.Z₀ e) (r : Fin J) (j : Fin 3) :
    Tendsto (fun i => x.Lr i r j) atTop
      (𝓝 ((e.D a x.lam).eval (x.D.z r) * (e.P j).eval (x.lam*x.D.z r))) := by
  rw [← represented_values he]
  apply (tendsto_finsetSum univ fun k _ =>
    (x.values_limit r k j).const_mul (omega a (x.D.z r) k)).congr'
  exact Eventually.of_forall fun i => (rows_nodes x.hd x.hl.1 (x.system_det i) _ r j).symm

theorem leading_T (he : represents a x.Z₀ e) (r : Fin J) (j : Fin 3) :
    Tendsto (fun i => x.Tr i r j) atTop
      (𝓝 ((e.D a x.lam).eval (x.D.z r/x.lam) * (e.P j).eval (x.D.z r))) := by
  have ht := represented_values he x.lam (x.D.z r / x.lam) j
  rw [mul_div_cancel₀ _ x.hl.1.ne] at ht
  rw [← ht]
  exact tendsto_finsetSum univ fun k _ =>
    (x.regular_limit r k j).const_mul (omega a (x.D.z r / x.lam) k)

@[expose] def hRes (x : BadSequence a J) (i : ℕ) (r : Fin J) (j : Fin 3) : ℝ :=
  -x.D.ξ r * cross (x.Lr i r) (x.Tr i r) j

theorem hRes_limit (he : represents a x.Z₀ e) (r : Fin J) (j : Fin 3) :
    Tendsto (fun i => x.hRes i r j) atTop (𝓝 (resU x.D x.lam (e.D a x.lam) e.P r j)) := by
  obtain ⟨k,l,h⟩ := cross_component j
  have ht := (((leading_L he r k).mul (leading_T he r l)).sub
    ((leading_L he r l).mul (leading_T he r k))).const_mul (-x.D.ξ r)
  have hv := eval_V e.P he.1.P_bound x.lam (x.D.z r) j
  rw [h] at hv
  simp only [evalRow] at hv
  simp only [hRes,h,resU]
  convert ht using 2
  linear_combination x.D.ξ r * (e.D a x.lam).eval (x.D.z r) * (e.D a x.lam).eval (x.D.z r/x.lam) * hv

theorem h_decomp (x : BadSequence a J) (i : ℕ) (j : Fin 3) :
    ∃ f : RPoly, f.natDegree ≤ 2*d a ∧ x.H i j = embed f +
      partials x.D.z (fun r => x.s i * x.hRes i r j) := by
  apply partials_decomp x.hd.2.1 (x.H_clear i j)
  intro r
  convert normal_res x.hd x.lam (x.s i) (x.Y i) r j using 1
  · rfl
  simp only [hRes,Lr,Tr]
  ring

end BadSequence
end CriticalFeedback.Reflection
