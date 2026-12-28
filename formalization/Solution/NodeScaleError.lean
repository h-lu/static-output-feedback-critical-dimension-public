module

public import Solution.DividedDifference

/-! # Vanishing relative error for all normalized high coefficients -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem recovered.to_zero (h : recovered a e y χ ρ v l) : Tendsto ρ atTop (𝓝 0) :=
  tendsto_nhds_of_tendsto_nhdsWithin h.1

theorem recovered.power_error (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) :
    Tendsto (fun i => (ρ i)^(K₀ a) / (v i).normN a e (-1)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := h.2.2.2.1.exists_pos
  obtain ⟨b,_,hb',_,hu⟩ := uniformCore a e ha hg
  have ht := h.to_zero.const_mul (B/b)
  rw [mul_zero] at ht
  apply squeeze_zero' (h.2.1.mono fun i hi => div_nonneg (pow_nonneg hi.1.le _) hi.2.2.le) _ ht
  filter_upwards [h.2.1,hb.bound,h.to_zero.eventually (eventually_lt_nhds zero_lt_one)]
    with i hi hi' ht
  obtain ⟨hp,hv,hn⟩ := hi
  let T₀ := (v i).core.T e a (-1) (ρ i)
  have hl : b*(ρ i)^(e.g+4*e.ℓ+4) ≤ T₀ :=
    (hu _ (by norm_num) _ hv.1).2.2.2.2.2 _ hp ht
  have ht' := (mul_pos hb' (pow_pos hp _)).trans_le hl
  rw [Real.norm_of_nonneg hn.le,Real.norm_of_nonneg (mul_pos (pow_pos hp e.g) ht').le] at hi'
  rw [div_le_iff₀ hn]
  calc
    _ ≤ (ρ i)^(2*e.g+4*e.ℓ+4+1) := pow_le_pow_of_le_one hp.le ht.le (hg.gap_lt ha)
    _ = (ρ i/b)*((ρ i)^e.g*(b*(ρ i)^(e.g+4*e.ℓ+4))) := by
      rw [show 2*e.g+4*e.ℓ+4+1=e.g+(e.g+4*e.ℓ+4)+1 by omega,pow_succ,pow_add]
      field_simp
    _ ≤ (ρ i/b)*((ρ i)^e.g*T₀) := by gcongr
    _ ≤ (ρ i/b)*(B*(v i).normN a e (-1)) := mul_le_mul_of_nonneg_left hi' (by positivity)
    _ = _ := by ring

@[expose] def Chart.weighted (V : Chart) (a : ℕ) (e : Grades) (M : Moments ℝ a)
    (t : ℝ) (k : ℕ) :=
  t^k * applyMom a M (X^k * dilate t (V.core.H e a (-1))) / V.normN a e (-1)

theorem recovered.weighted (h : recovered a e y χ ρ v l)
    (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ) {k : ℕ} (hk : k ≤ e.g) :
    Tendsto (fun i => (v i).weighted a e M (ρ i) k) atTop (𝓝 (l.u.coeff (e.s₀+(k+1)))) := by
  have hH := h.2.2.2.2.1.H ha (h.2.1.mono fun _ hi => hi.2.1.1)
    (l := fun _ => -1) tendsto_const_nhds
  have hq := dividedSum_limit hH h.to_zero a y (fun i => χ i*y i^K₀ a)
  have hz := (h.power_error ha hg).mul (hq.coeffs (K₀ a-(k+1)))
  rw [zero_mul] at hz
  have ht := (h.2.2.2.2.2.1.coeffs (e.s₀+(k+1))).sub hz
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.2.1] with i hi
  have he := high_error ha hg hr hi.2.1 (i := k+1) (by omega) (by have := hg.gap_lt ha;omega)
  simp only [Nat.add_sub_cancel,chartErr] at he
  rw [normalize_high,Chart.weighted,div_mul_eq_mul_div,← sub_div]
  congr 1
  rw [← he,sub_sub_cancel]

theorem weighted_nodes (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ)
    {V : Chart} (hx : V.core.ok e) (t : ℝ) {k : ℕ} (hk : k ≤ e.g) :
    V.weighted a e M t k =
      (∑ i, χ i * (V.core.H e a (-1)).eval (t*y i) * (t*y i)^k) / V.normN a e (-1) := by
  have hd : (X^k*dilate t (V.core.H e a (-1))).natDegree ≤ 40*d a := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have hh := (dil_degree t _).trans (hx.H_bound ha (-1))
    have hm := hg.mom ha
    omega
  rw [Chart.weighted,hr.2.2 _ hd,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_X_pow,eval_dilate,mul_pow]
  ring

end CriticalFeedback.Reflection
