module

public import Solution.PiScale

/-! # Passage of the reciprocal divisibility to the sharp limit -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

open CriticalFeedback.Dilation (dilHom dilHom_C dilHom_mul dilHom_def)
variable {c D p : RPoly} {b u : ℝ} {V : Chart} {t : ℝ}

theorem unitScale_dvd {q : RPoly} (hq : q ≠ 0) (ht : t ≠ 0) :
    unitScale t q ∣ dilate t q := by
  refine ⟨C (coeffNorm (dilate t q)),?_⟩
  rw [unitScale,mul_comm _ (C (coeffNorm _)),← mul_assoc,← map_mul,
    mul_inv_cancel₀ (scale_positive hq ht).ne',map_one,one_mul]

theorem Chart.pi_div (ha : 1 ≤ a) (hg : e.ok a) (ht : 0 < t)
    (hv : V.ok a e y χ t (-1)) (hn : 0 < V.normN a e (-1)) :
    let P := piScale a e y χ t V
    unitScale t (V.core.barD e a (-1)) ∣
      C (phase a e) * P * dilate (-1) P * dilate t (V.core.barW e) -
      C ((t^(e.g+1)*V.ratio a e t)^2 * (normalize a e (-1) V).β) * dilate t (V.core.barY e a (-1)) := by
  intro P
  obtain ⟨q,hq⟩ := hv.2.2.2.1
  have hd := congrArg (dilHom t) hq
  apply (unitScale_dvd (hv.1.barD_ne ha hg) ht.ne').trans
  let r := t/V.core.T e a (-1) t
  refine ⟨(C r)^2*dilHom t q,?_⟩
  rw [← Chart.shift_beta ht hn]
  simp only [map_sub,map_mul,dilHom_C,inv_neg,inv_one] at hd
  change C (phase a e) * (C r * dilHom t _) * dilHom (-1) (C r * dilHom t _) *
    dilHom t _ - C (r^2 * V.β) * dilHom t _ = dilHom t _ * _
  rw [map_mul,dilHom_C,dilHom_mul,mul_comm t (-1),map_mul,map_pow]
  simp only [← dilHom_def,dilHom_mul] at hd
  unfold phase
  linear_combination (C r)^2 * hd

theorem dilate_zero_value (q : RPoly) : dilate 0 q = C (q.coeff 0) := by
  rw [dilate,map_zero,zero_mul,comp_zero,← coeff_zero_eq_eval_zero]

theorem ScaleData.beta_limit (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) :
    Tendsto (fun i => ((ρ i)^(e.g+1)*(v i).ratio a e (ρ i))^2 * (normalize a e (-1) (v i)).β)
      atTop (𝓝 0) := by
  have ht := (((h.to_zero.pow (e.g+1)).mul s.ratio).pow 2).mul s.bLimit
  simpa only [zero_pow (Nat.succ_ne_zero _),zero_mul,zero_pow (by decide : 2 ≠ 0)] using ht

theorem ScaleData.div (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ)
    (hl : l.ok a e) (hrig : l.rigid a e) :
    let P := piStar a M (Hsharp c D)
    D ∣ P * P.comp (-X) := by
  intro P
  have hp := s.piLimit h ha hg hr
  have hf := (hp.scaled (tendsto_const_nhds (x := phase a e))).prod
    (dilated_limit hp (tendsto_const_nhds (x := (-1:ℝ))))
  have hw := hf.prod (dilated_limit h.barW h.to_zero)
  have hy := (dilated_limit (h.barY ha) h.to_zero).scaled (s.beta_limit h)
  have hd := dvd_limit s.dLimit.coeffs (hw.sub hy) (of_norm_one s.normD)
    (h.2.1.mono fun i hi => Chart.pi_div ha hg hi.1 hi.2.1 hi.2.2)
  rw [map_zero,zero_mul,sub_zero,dilate_zero_value,dil_minus] at hd
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hl.W_coeff hrig))
  have hu' := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (phase_ne a e))
  exact hu'.dvd_mul_left.mp (by rw [← mul_assoc]; exact hu.dvd_mul_right.mp hd)

end CriticalFeedback.Reflection
