module

public import Solution.SharpMoments

/-! # The rescaled divided differences and the limit polynomial at the nodes -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

open CriticalFeedback.Dilation (dilHom dilHom_def dilHom_X dilHom_C)
variable {c D p : RPoly} {b u : ℝ} {V : Chart} {t : ℝ}

theorem divide_scaled (H : RPoly) (y t T : ℝ) :
    divided (C T⁻¹ * dilate t H) y = C (t/T)*dilate t (divided H (t*y)) := by
  have hh := congrArg (dilHom t) (divided_mul H (t*y))
  simp only [map_mul,map_sub,dilHom_X,dilHom_C] at hh
  apply mul_left_cancel₀ (monic_X_sub_C y).ne_zero
  rw [divided_mul,eval_mul,eval_C,eval_dilate,div_eq_mul_inv,map_mul,map_mul,← dilHom_def,
    ← dilHom_def]
  linear_combination -C T⁻¹ * hh

theorem Chart.shift_ratio (V : Chart) (a : ℕ) (e : Grades) {t : ℝ} (ht : 0 < t) :
    t^(e.g+1) * V.ratio a e t = t/V.core.T e a (-1) t * V.normN a e (-1) := by
  rw [ratio,pow_succ]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem Chart.shift_beta (ht : 0 < t) (hn : 0 < V.normN a e (-1)) :
    (t / V.core.T e a (-1) t)^2 * V.β =
      (t^(e.g+1)*V.ratio a e t)^2 * (normalize a e (-1) V).β := by
  rw [shift_ratio _ _ _ ht,normalize]
  field_simp

theorem piScale_eq (ht : 0 < t) (hn : 0 < V.normN a e (-1)) (y χ : Weights a) :
    piScale a e y χ t V =
      C (t^(e.g+1) * V.ratio a e t) * dilate t (normalize a e (-1) V).π₀ +
      dividedSum a y χ 1 (C (V.core.T e a (-1) t)⁻¹ * dilate t (V.core.H e a (-1))) := by
  simp only [piScale,Chart.bigPi,Chart.shift_ratio _ _ _ ht,normalize,dividedSum,one_mul,
    ← dilHom_def,map_add,map_sum,map_mul,dilHom_C,mul_add,mul_sum]
  congr 1
  · rw [mul_assoc,← mul_assoc (C (V.normN a e (-1))),← map_mul,mul_inv_cancel₀ hn.ne',
      map_one,one_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [dilHom_def,dilHom_def,divide_scaled,mul_left_comm]

theorem ScaleData.piLimit (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ) :
    PolyLimit (e.g+2*e.M a) (fun i => piScale a e y χ (ρ i) (v i)) (piStar a M (Hsharp c D)) := by
  have ht := (h.to_zero.pow (e.g+1)).mul s.ratio
  rw [zero_pow (Nat.succ_ne_zero _),zero_mul] at ht
  have hp := (dilated_limit s.pLimit h.to_zero).scaled ht
  rw [map_zero,zero_mul] at hp
  have hd := s.hLimit.1.trans (show e.g+2*e.M a ≤ 40*d a by have := hg.mom ha;omega)
  have hh := dividedSum_limit s.hLimit (tendsto_const_nhds (x := (1:ℝ))) a y χ
  have hx : dividedSum a y χ 1 (Hsharp c D) = piStar a M (Hsharp c D) := by
    rw [dividedDifference a M y χ _ hr hd]
    simp only [dividedSum,one_mul]
  have hu := hp.add hh
  rw [zero_add,hx,max_eq_right (by have := hg.sK ha;omega : e.s₀ ≤ e.g+2*e.M a)] at hu
  exact hu.congr (h.2.1.mono fun i hi => (piScale_eq hi.1 hi.2.2 y χ).symm)

end CriticalFeedback.Reflection
