module

public import Solution.MovingCore
public import Solution.SharpDivisibility

/-! # Uniform control on fixed discs via the derivative of the scaled expression -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {z : ℕ → ℂ} {α : ℂ} {P : ℕ → RPoly} {q : RPoly} {n : ℕ}

theorem atC_hasDeriv (q : RPoly) (x : ℂ) :
    HasDerivAt (fun z => atC q z) (atC (derivative q) x) x := by
  simpa only [derivative_map,atC_map] using (q.map Complex.ofRealHom).hasDerivAt x

theorem atC_deriv_limit (hp : PolyLimit n P q) (hz : Tendsto z atTop (𝓝 α)) :
    Tendsto (fun i => atC (derivative (P i)) (z i)) atTop (𝓝 (atC (derivative q) α)) := by
  simpa only [diffQuot,ite_true] using diffQuot_limit hp hz hz

theorem atC_scaled_deriv (hp : PolyLimit n P q) (hz : Tendsto z atTop (𝓝 α))
    (ht : Tendsto ρ atTop (𝓝[>] 0)) :
    Tendsto (fun i => atC (derivative (dilate (ρ i) (P i))) (z i)) atTop (𝓝 0) := by
  have he := atC_deriv_limit (dilated_limit hp (tendsto_nhds_of_tendsto_nhdsWithin ht)) hz
  rw [dilate_zero_value,derivative_C,atC,eval₂_zero] at he
  exact he

@[expose] def oddNum (a : ℕ) (e : Grades) (v : Chart) := X^(2*r a+1)*hSharp e v.core

theorem oddExpression_deriv {x : ℂ} {t : ℝ} (V : Chart)
    (hn : atC (unitFactor a) (t*x) ≠ 0) :
    HasDerivAt (oddExpression a e V t)
      (atC (derivative (dilate t (V.core.barY e a (-1)))) x +
        (atC (derivative (dilate t (oddNum a e V))) x * atC (unitFactor a) (t*x) -
        atC (oddNum a e V) (t*x) * atC (derivative (dilate t (unitFactor a))) x) /
        (atC (unitFactor a) (t*x))^2) x := by
  have hh := (atC_hasDeriv (dilate t (V.core.barY e a (-1))) x).add
    ((atC_hasDeriv (dilate t (oddNum a e V)) x).div (atC_hasDeriv (dilate t (unitFactor a)) x)
      (by rw [atC_dilate];exact hn))
  simp only [atC_dilate] at hh
  have he : oddExpression a e V t =
      (fun z : ℂ => atC (V.core.barY e a (-1)) (t*z)) +
      (fun z : ℂ => atC (oddNum a e V) (t*z)) / (fun z : ℂ => atC (unitFactor a) (t*z)) := by
    funext z
    simp only [oddExpression,oddNum,atC_mul,atC_Xpow,Pi.add_apply,Pi.div_apply]
  rw [he];exact hh

theorem coreLimit.odd_deriv (h : coreLimit e (fun i => (v i).core) l.core)
    (ha : 1 ≤ a) (ht : Tendsto ρ atTop (𝓝[>] 0)) (hz : Tendsto z atTop (𝓝 α)) :
    Tendsto (fun i => deriv (oddExpression a e (v i) (ρ i)) (z i)) atTop (𝓝 0) := by
  have hd := atC_scaled_deriv (h.reverseY ha) hz ht
  have hn := (Converges.constant (X^(2*r a+1))).prod h.sharpH
  have hdn := atC_scaled_deriv hn hz ht
  have hdu := atC_scaled_deriv (Converges.constant (unitFactor a)) hz ht
  have hu := unit_limit ha ht hz
  have hu' := Complex.ofReal_ne_zero.mpr (mu_pos a).ne'
  have he := hd.add (((hdn.mul hu).sub
    ((atC_limit hn (scale_to_zero ht hz)).mul hdu)).div (hu.pow 2) (pow_ne_zero _ hu'))
  rw [zero_mul,mul_zero,sub_zero,zero_div,zero_add] at he
  exact he.congr' ((hu.eventually_ne hu').mono fun i hi =>
    (oddExpression_deriv (e := e) (v i) hi).deriv.symm)

theorem coreLimit.odd_disc (h : coreLimit e (fun i => (v i).core) l.core)
    (ha : 1 ≤ a) (ht : Tendsto ρ atTop (𝓝[>] 0)) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ x : ℂ, ‖x‖ ≤ R →
      atC (unitFactor a) (ρ i*x) ≠ 0 ∧ ‖deriv (oddExpression a e (v i) (ρ i)) x‖ ≤ 1 := by
  by_contra hn
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hb (i) : ∃ x : ℂ, ‖x‖ ≤ R ∧ ¬(atC (unitFactor a) (ρ (φ i)*x) ≠ 0 ∧
      ‖deriv (oddExpression a e (v (φ i)) (ρ (φ i))) x‖ ≤ 1) := by
    obtain ⟨x,hx⟩ := not_forall.mp (hf i)
    exact ⟨x,not_imp.mp hx⟩
  choose w hw hw' using hb
  obtain ⟨α,_,ψ,hψ,hz⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq (x := w) fun i => by
    rw [Metric.mem_closedBall,dist_zero_right];exact hw i
  have hθ := (hφ.comp hψ).tendsto_atTop
  have hu := (unit_limit ha (ht.comp hθ) hz).eventually_ne
    (Complex.ofReal_ne_zero.mpr (mu_pos a).ne')
  have hd := (coreLimit.odd_deriv (v := v ∘ φ ∘ ψ) (l := l) (h.along hθ) ha (ht.comp hθ) hz).norm
  obtain ⟨i,hi⟩ := (hu.and (hd.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1))).exists
  exact hw' (ψ i) hi

theorem coreLimit.odd_lipschitz (h : coreLimit e (fun i => (v i).core) l.core)
    (ha : 1 ≤ a) (ht : Tendsto ρ atTop (𝓝[>] 0)) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      let f := oddExpression a e (v i) (ρ i)
      ‖f y - f x‖ ≤ ‖y-x‖ := by
  filter_upwards [h.odd_disc ha ht R] with i hi
  intro x y hx hy f
  have hs (z) : z ∈ Metric.closedBall (0:ℂ) R ↔ ‖z‖ ≤ R := by
    rw [Metric.mem_closedBall,dist_zero_right]
  have hh (z) (hz : z ∈ Metric.closedBall (0:ℂ) R) : DifferentiableAt ℂ f z :=
    (oddExpression_deriv (e := e) (v i) (hi z ((hs z).mp hz)).1).differentiableAt
  simpa only [one_mul] using (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le hh
    (fun z hz => (hi z ((hs z).mp hz)).2) ((hs x).mpr hx) ((hs y).mpr hy)

end CriticalFeedback.Reflection
