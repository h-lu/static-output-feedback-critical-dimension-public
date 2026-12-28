module

public import Solution.NodeExpansion

/-! # Vanishing of the remainder beyond the scale of the nodes -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {V : Chart} {t : ℝ} {x : ℂ} {z : ℕ → ℂ}
  {c D p : RPoly} {b u : ℝ}

theorem Chart.remainder_eq (hz : atC (V.core.H e a (-1)) x = 0)
    (hx : x ≠ 0) (ht : t ≠ 0) (hT : V.core.T e a (-1) t ≠ 0) (y : ℝ) :
    (1 - (t:ℂ)/x*y) * V.remainder a e t y x =
      ((t:ℂ)/x) * (y:ℂ)^(e.g+1) *
        (Complex.ofReal ((C (V.core.T e a (-1) t)⁻¹ * dilate t (V.core.H e a (-1))).eval y)) /
        (V.ratio a e t : ℂ) := by
  have hm := atC_divided_mul (V.core.H e a (-1)) x (t*y)
  rw [hz,sub_zero,Complex.ofReal_mul] at hm
  rw [remainder,eval_mul,eval_C,eval_dilate,ratio]
  push_cast
  rw [← hm,div_div_eq_mul_div]
  have ht' := Complex.ofReal_ne_zero.mpr ht
  have hT' := Complex.ofReal_ne_zero.mpr hT
  rw [← mul_div_assoc]
  congr 1
  rw [mul_pow,pow_succ (t:ℂ)]
  field_simp

theorem ScaleData.remainder (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hx : ∀ᶠ i in atTop, z i ≠ 0 ∧ atC ((v i).core.H e a (-1)) (z i) = 0)
    (hf : Tendsto (fun i => (ρ i:ℂ)/z i) atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun i => (v i).remainder a e (ρ i) r (z i)) atTop (𝓝 0) := by
  have hl := (s.hLimit.at_point r).ofReal
  have hd := (tendsto_const_nhds (x := (1:ℂ))).sub (hf.mul_const (r:ℂ))
  rw [zero_mul,sub_zero] at hd
  have ht := ((((hf.mul_const ((r:ℂ)^(e.g+1))).mul hl).div s.ratio.ofReal
    (Complex.ofReal_ne_zero.mpr s.pos.ne')).div hd one_ne_zero)
  rw [zero_mul,zero_mul,zero_div,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [h.2.1,hx,hd.eventually_ne one_ne_zero] with i hi he hh
  simp only [Pi.div_apply]
  rw [← Chart.remainder_eq he.2 he.1 hi.1.ne' (hi.2.1.1.T_pos ha hg hi.1).ne',
    mul_div_cancel_left₀ _ hh]

theorem ScaleData.outer_limit (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ)
    (hx : ∀ᶠ i in atTop, z i ≠ 0 ∧ atC ((v i).core.H e a (-1)) (z i) = 0)
    (hf : Tendsto (fun i => (ρ i:ℂ)/z i) atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun i => (v i).expanded a e y χ (ρ i) (z i)) atTop (𝓝 (l.u.coeff e.R : ℂ)) := by
  have hp := (hz.pow (e.g+1)).mul (atC_limit s.pLimit hz)
  have ht := h.block_limit ha hg hr hz
  have hu := tendsto_finsetSum (univ : Finset (Fin (J a))) fun i _ =>
    (s.remainder h ha hg hx hf (y i)).const_mul (χ i:ℂ)
  have he := (hp.add ht).add hu
  simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,zero_add,mul_zero,sum_const_zero,add_zero] at he
  exact he.congr' (hx.mono fun i hi => (Chart.expansion y χ (ρ i) hi.2).symm)

end CriticalFeedback.Reflection
