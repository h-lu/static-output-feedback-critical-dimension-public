module

public import Solution.FirstComparison

/-! # Vanishing of the evaluation scalar at reflection -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {q a : ℕ → ℝ} {B V : ℕ → RPoly} {F : RPoly}

theorem factorW_limit (hd : d.valid) (hc : d.centered) (ht : Tendsto q atTop (𝓝 (-1))) :
    Tendsto (fun i => factorW d (q i)) atTop (𝓝 (factorW d (-1))) ∧ factorW d (-1) ≠ 0 := by
  let s := layout d
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  constructor
  · exact (((ht.pow (s.g.choose 2)).const_mul _).div (ht.pow (TG s))
      (pow_ne_zero _ hn)).mul ((ht.pow s.g).sub_const 1)
  simp only [factorW,sign,(odd_g hd hc).neg_one_pow]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn))
    (pow_ne_zero _ hn)) (by norm_num)

theorem comparison_limit (hd : d.valid) (hc : d.centered) (ht : Tendsto q atTop (𝓝 (-1)))
    (h : ∀ i, comparison d (q i) (a i) (B i) (V i))
    (hv : CoeffTendsto atTop V F) : Tendsto a atTop (𝓝 0) := by
  have he := ((ht.inv₀ (by norm_num : (-1:ℝ) ≠ 0)).pow (top d)).const_mul (sign (top d))
  rw [show (-1:ℝ)⁻¹ = -1 by norm_num,show (-1:ℝ)^(top d) = sign (top d) from rfl,sign_sq] at he
  have hb := energy_limit ht (fun i => (h i).1) (fun i => (h i).2.1)
    (he.congr' (Eventually.of_forall fun i => (h i).2.2.1.symm))
  have hV := hv.in_grade (Eventually.of_forall fun i => (h i).2.2.2.1)
  have hs : Tendsto (fun i => sc (B i*V i)) atTop (𝓝 (sc (P (top d)*F))) :=
    (hb.prod hV).linear scMap
  have hu : F.natDegree ≤ d.L-1 := hV.1
  have := hd.2.2.1
  rcases show d.e = 0 ∨ d.e = 1 by omega with hz|ho
  · have hj : top d = d.L-1 := by simp [top,hz]
    have hk := ((hv (d.L-1)).div (ht.pow (layout d).g)
      (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))).const_mul (sign (top d))
    have hf := tendsto_nhds_unique hs (hk.congr' (Eventually.of_forall fun i =>
      ((h i).2.2.2.2.1 hz).1.symm))
    rw [sc_top (hu.trans hj.ge),(odd_g hd hc).neg_one_pow,div_neg,div_one,
      mul_right_inj' (show sign (top d) ≠ 0 from pow_ne_zero _ (by norm_num)),hj] at hf
    have h0 : F.coeff (d.L-1) = 0 := by linarith
    have hq := (ht.pow ((layout d).g*d.b)).mul (hv (d.L-1))
    rw [h0,mul_zero] at hq
    exact hq.congr' (Eventually.of_forall fun i => ((h i).2.2.2.2.1 hz).2.symm)
  have hj : F.natDegree < top d := by unfold top;omega
  rw [sc_top hj.le,coeff_eq_zero_of_natDegree_lt hj,mul_zero] at hs
  obtain ⟨hw,hn⟩ := factorW_limit hd hc ht
  have hh := hs.div hw hn
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [hw.eventually_ne hn] with i hi
  rw [Pi.div_apply,(h i).2.2.2.2.2 ho,mul_div_cancel_right₀ _ hi]

theorem vanishingEvaluation : VanishingEvaluation := by
  intro d hd hc q a U G ht h
  have hp := ht.eventually (eventual_positive (top d))
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,hψ,he⟩ := eventually_strict (hφ.eventually hp)
  let t := φ ∘ ψ
  have ht' : Tendsto t atTop atTop := hφ.comp hψ.tendsto_atTop
  have hh (i) := (h (t i)).2.grades
  obtain ⟨χ,Z,Y,hχ,hZ,hY⟩ := pair_compact (fun i => (hh i).1) (fun i => (hh i).2.1)
    (fun i => (hh i).2.2.1) (fun i => (hh i).2.2.2)
  choose B hB using fun i => (h (t i)).2.compare hd hc (h (t i)).1 (he i)
  exact ⟨ψ ∘ χ,comparison_limit hd hc (ht.comp (ht'.comp hχ.tendsto_atTop))
    (fun i => hB (χ i)) (high_coeffs hZ hY)⟩

end CriticalFeedback.Dilation.Centered
