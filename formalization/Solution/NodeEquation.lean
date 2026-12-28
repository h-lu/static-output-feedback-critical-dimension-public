module

public import Solution.LastValues

/-! # The nodal equation from the second reduced form -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem variation_insert_zero {U Y : Vec n} (h : applyV U Y = 0) :
    insertV (variation U 0) Y = scaleV (applyV U (deriv Y 1)) U := by
  have hv : wedge (0 : Vec n) (deriv 0 1) = 0 := by ext i j : 1; simp [wedge]
  have ht := derivative_applyV U Y
  rw [h,derivative_zero,eq_comm,add_eq_zero_iff_eq_neg] at ht
  rw [variation,hv,scaleM_zero_form,sub_zero,insert_wedge,h,scaleV_zero,zero_sub,ht]
  funext i
  simp [scaleV]

namespace Move
variable {d : Size} {w : Fin (ell d) → ℝ} {γ : ℕ → ℝ} {a : ℕ → SecondData (layout d)}
  {z : LastData (layout d)}

theorem second.node_variation {r : ℝ} {u : SecondData (layout d)} (h : second d r false u)
    (hd : d.valid) (hm : d.moving) (hr : r ≠ 0) (hw : nodes d w)
    (i : Fin (ell d)) (j : Fin (layout d).n) :
    (insertV (variation u.v.R u.v.S) (deriv (scaleV (C r⁻¹) u.v.rows.B) (nB (layout d))) j).eval (w i) =
      (w i ^ lam d * (Q d).eval (w i)) * ((scaleV (C r⁻¹) (Z₀ d u)) j).eval (w i) +
      (2*(K d).eval (w i)) * (u.v.R j).eval (w i) := by
  obtain ⟨_,_,_,_,_,hv,_,_,_,_,_,hb⟩ := reducedForms d hd hm _ _ h
  have hz := (deletedCovector d hd hm _ _ h).1
  rw [deriv_scale,insert_scale,hv,insert_add_form,insert_add_form,insert_scaleM,insert_scaleM,
    insert_scaleM,← Values.Bstar,hb,← hz]
  simp only [scaleV,Pi.add_apply,eval_mul,eval_C,eval_add,eval_pow,eval_X,hw.2,zero_mul,zero_add]
  field_simp

theorem lastAlong.node_equation (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (i : Fin (ell d)) :
    (applyV z.R z.Bnext).eval (w i) • atNode z.R (w i) =
      (w i ^ lam d * (Q d).eval (w i)) • atNode z.Z (w i) +
        (2*(K d).eval (w i)) • atNode z.R (w i) := by
  have hv := h.2.2.1.variation h.unscaled
  have hb := h.2.2.2.2.1.deriv (nB (layout d))
  have he : insertV (variation z.R 0) (deriv z.B (nB (layout d))) =
      scaleV (applyV z.R z.Bnext) z.R := by
    rw [variation_insert_zero (h.B_kills hd hm _ le_rfl),LastData.Bnext,deriv_succ z.B (nB (layout d))]
  have ht := hv.insert hb
  rw [he] at ht
  funext j
  have hl := (ht j).at_point (w i)
  rw [scaleV,eval_mul] at hl
  have hr := (((h.2.2.2.2.2.2.2 j).at_point (w i)).const_mul
    (w i ^ lam d * (Q d).eval (w i))).add
      (((h.2.2.1 j).at_point (w i)).const_mul (2*(K d).eval (w i)))
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun k =>
    (h.2.1 k).2.node_variation hd hm (h.2.1 k).1 hw i j)) hr

end Move
end CriticalFeedback.Dilation
