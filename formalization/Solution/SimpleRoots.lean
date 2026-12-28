module

public import Solution.PivotLimit
public import Solution.LocalBranch
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Continuation of a simple complex root in a fixed coefficient space -/

public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback

variable {n : ℕ} {p : RPoly} {w : ℕ → RPoly} {z : ℂ}

@[expose] def coeffVector (n : ℕ) (p : RPoly) (i : Fin (n+1)) := (p.coeff i.val : ℂ)

@[expose] def coeffEval (a : Fin (n+1) → ℂ) (z : ℂ) := ∑ i, a i * z^i.val

theorem coeffEval_eq (hp : p.natDegree ≤ n) :
    coeffEval (coeffVector n p) = fun x => (p.map Complex.ofRealHom).eval x := by
  funext x
  rw [eval_eq_sum_range' (n := n+1) (by rw [natDegree_map];omega),← Fin.sum_univ_eq_sum_range]
  simp only [coeffEval,coeffVector,coeff_map,Complex.ofRealHom_eq_coe]

theorem coeffEval_smooth (n : ℕ) :
    ContDiff ℂ 1 (fun t : (Fin (n+1) → ℂ) × ℂ => coeffEval t.1 t.2) := by
  apply ContDiff.sum
  intro i _
  fun_prop

theorem Converges.continue_root (h : PolyLimit n w p)
    (hz : (p.map Complex.ofRealHom).eval z = 0)
    (hd : (p.map Complex.ofRealHom).derivative.eval z ≠ 0) :
    ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 z) ∧
      ∀ᶠ i in atTop, ((w i).map Complex.ofRealHom).eval (v i) = 0 := by
  have ht : Tendsto (fun i => coeffVector n (w i)) atTop (𝓝 (coeffVector n p)) :=
    tendsto_pi_nhds.mpr fun i => Complex.continuous_ofReal.continuousAt.tendsto.comp (h.coeffs i.val)
  have he := coeffEval_eq h.1
  have hb : Function.Bijective (fderiv ℂ (coeffEval (coeffVector n p)) z) := by
    rw [he,Polynomial.fderiv]
    change Function.Bijective (fun x : ℂ => x * (p.map Complex.ofRealHom).derivative.eval z)
    exact ⟨fun _ _ e => mul_right_cancel₀ hd e,fun a => ⟨_,div_mul_cancel₀ a hd⟩⟩
  obtain ⟨g,hg,hc,hu,_⟩ := implicit_simple (f := coeffEval) (coeffEval_smooth n)
    (by rw [he];exact hz) hb
  refine ⟨fun i => g (coeffVector n (w i)),hg ▸ hc.tendsto.comp ht,?_⟩
  filter_upwards [h.2.1,ht.eventually hu] with i hi he'
  rw [coeffEval_eq hi] at he'
  exact he'

theorem Converges.full_degree (h : PolyLimit n w p) (hd : p.natDegree = n) (hp : p ≠ 0) :
    ∀ᶠ i in atTop, (w i).natDegree = n := by
  have hn : p.coeff n ≠ 0 := by rw [← hd];exact leadingCoeff_ne_zero.mpr hp
  filter_upwards [h.2.1,(h.coeffs n).eventually_ne hn] with i hi hk
  exact hi.antisymm (le_natDegree_of_ne_zero hk)

namespace Dilation

theorem P_separable (hn : 0 < n) : ((P n).map Complex.ofRealHom).Separable :=
  (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (P_shape n).1.ne_zero)
    (IsAlgClosed.splits _)).mp (P_nodes hn).1

theorem nodes_continue {ξ : ℝ} (hn : 0 < n) (hx : ξ ≠ 0)
    (h : PolyLimit n w (C ξ * P n)) (j : Fin n) :
    ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 (Complex.I * gaussNode j)) ∧
      ∀ᶠ i in atTop, ((w i).map Complex.ofRealHom).eval (v i) = 0 := by
  have he : ((P n).map Complex.ofRealHom).eval (Complex.I * gaussNode j) = 0 := by
    rw [eval_map]
    exact P_node j
  apply Converges.continue_root h
  · rw [Polynomial.map_mul,eval_mul,he,mul_zero]
  have hd := (P_separable hn).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := Complex.I * gaussNode j)
    (by rw [eval₂_id];exact he)
  rw [eval₂_id] at hd
  rw [Polynomial.map_mul,Polynomial.map_C,derivative_C_mul,eval_mul,eval_C]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) hd

end Dilation
end CriticalFeedback
