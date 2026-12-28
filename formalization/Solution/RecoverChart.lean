module

public import Solution.ChartContinuity
public import Solution.ScaledDivisibility

/-! # Recovery of unscaled chart data when the limiting inverse norm is positive -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {y χ : Weights a} {lam ρ : ℝ}
  {v : Chart} {l : Scaled} {L : ℕ → ℝ} {V : ℕ → Chart}

theorem undo_normalize (hl : lam ≠ 0) (hn : 0 < v.normN a e lam) :
    let f := normalize a e lam v
    C ((lam^(e.M a)*f.inv)⁻¹)*f.u = v.u ∧ C f.inv⁻¹*f.π₀ = v.π₀ ∧ f.β / f.inv^2 = v.β := by
  let N := v.normN a e lam
  have ht : N ≠ 0 := hn.ne'
  change C ((lam^(e.M a)*N⁻¹)⁻¹) * (C N⁻¹*(C (lam^(e.M a))*v.u)) = _ ∧
    C N⁻¹⁻¹*(C N⁻¹*v.π₀) = _ ∧ (v.β/N^2)/(N⁻¹)^2 = _
  constructor
  · rw [← mul_assoc (C N⁻¹),← mul_assoc,← map_mul,← map_mul]
    rw [show ((lam^(e.M a)*N⁻¹)⁻¹*(N⁻¹*lam^(e.M a))) = 1 by field_simp,map_one,one_mul]
  constructor
  · rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (inv_ne_zero ht),map_one,one_mul]
  field_simp

theorem recover_norm (a : ℕ) (e : Grades) (hi : 0 < l.inv) (hn : coeffNorm l.u = 1) :
    (recover a e l).normN a e (-1) = l.inv⁻¹ := by
  rw [Chart.normN,Chart.scaled,recover]
  simp only
  rw [← mul_assoc,← map_mul,show (-1:ℝ)^(e.M a)*((-1:ℝ)^(e.M a)*l.inv)⁻¹ = l.inv⁻¹ by
    have ht : (-1:ℝ)^(e.M a) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_inv,mul_inv_cancel_left₀ ht]]
  rw [coeffNorm_scale,abs_of_pos (inv_pos.mpr hi),hn,mul_one]

theorem normalize_recover (a : ℕ) (e : Grades) (hi : 0 < l.inv) (hn : coeffNorm l.u = 1) :
    normalize a e (-1) (recover a e l) = l := by
  rw [normalize,recover_norm _ _ hi hn,inv_inv]
  simp only [Chart.scaled,recover]
  have ht : (-1:ℝ)^(e.M a) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_assoc (C l.inv),← mul_assoc (C l.inv * _),← mul_assoc (C l.inv),← map_mul,
    ← map_mul,← map_mul]
  have he : l.inv*(-1:ℝ)^(e.M a)*((-1:ℝ)^(e.M a)*l.inv)⁻¹ = 1 := by
    rw [mul_comm l.inv,mul_inv_cancel₀ (mul_ne_zero ht hi.ne')]
  rw [he,mul_inv_cancel₀ hi.ne',map_one,one_mul,one_mul,
    show (l.β/l.inv^2)/(l.inv⁻¹)^2 = l.β by field_simp]

theorem firstLimit.unit (h : firstLimit a e y χ ρ L V l) : coeffNorm l.u = 1 :=
  unit_poly_limit h.2.2.2.2.1 (h.2.2.1.mono fun _ hi => normalize_unit hi)

theorem firstLimit.recovered (ha : 1 ≤ a) (hg : e.ok a)
    (h : firstLimit a e y χ ρ L V l) (hi : 0 < l.inv) :
    (recover a e l).ok a e y χ ρ (-1) ∧ normalize a e (-1) (recover a e l) = l := by
  have hn := h.unit
  obtain ⟨hl,hv,hp,hx,hu,hπ,hb,he⟩ := h
  have ht := tendsto_nhds_of_tendsto_nhdsWithin hl
  have hs := hp.mono fun i h => undo_normalize (hv i).1.1.ne h
  refine ⟨chart_closed ha hg (by norm_num) ht (Eventually.of_forall fun i => (hv i).2)
    hx ?_ ?_ ?_,normalize_recover a e hi hn⟩
  · exact (hu.scaled (((ht.pow (e.M a)).mul he).inv₀
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hi.ne'))).congr (hs.mono fun _ h => h.1)
  · exact (hπ.scaled (he.inv₀ hi.ne')).congr (hs.mono fun _ h => h.2.1)
  exact (hb.div (he.pow 2) (pow_ne_zero _ hi.ne')).congr' (hs.mono fun _ h => h.2.2)

end CriticalFeedback.Reflection
