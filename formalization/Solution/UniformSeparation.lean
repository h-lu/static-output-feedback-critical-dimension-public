module

public import Solution.CoefficientNorm

/-!
# Uniform separation near a coprime pair

Only the multipliers are subject to grade bounds. The approximating
target polynomials need no common bound on their degrees.
-/
public section
noncomputable section
open Finset Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {a b : ℕ} {J W D H : RPoly}

theorem coprime_no_relation (hj : J ≠ 0) (hw : W ≠ 0) (hc : IsCoprime J W)
    (ha : a < W.natDegree ∨ b < J.natDegree)
    (hd : grade a D) (hh : grade b H) (he : J*D+W*H = 0) : D = 0 ∧ H = 0 := by
  rcases ha with ha|ha
  · have hz : W ∣ D := hc.symm.dvd_of_dvd_mul_left
      ⟨-H,by rw [mul_neg];exact add_eq_zero_iff_eq_neg.mp he⟩
    have h : D = 0 := by
      by_contra hh'
      exact ha.not_ge ((natDegree_le_of_dvd hz hh').trans (grade_nat.mp hd))
    rw [h,mul_zero,zero_add] at he
    exact ⟨h,(mul_eq_zero.mp he).resolve_left hw⟩
  · have hz : J ∣ H := hc.dvd_of_dvd_mul_left
      ⟨-D,by rw [mul_neg];exact add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans he)⟩
    have h : H = 0 := by
      by_contra hh'
      exact ha.not_ge ((natDegree_le_of_dvd hz hh').trans (grade_nat.mp hh))
    rw [h,mul_zero,add_zero] at he
    exact ⟨(mul_eq_zero.mp he).resolve_left hj,h⟩

theorem normalize_relation {j w : RPoly} {c : ℝ} (hc : 0 < c)
    (hd : grade a D) (hh : grade b H)
    (he : c * coeffNorm (j*D+w*H) < coeffNorm D + coeffNorm H) :
    ∃ D H : RPoly, grade a D ∧ grade b H ∧ coeffNorm D + coeffNorm H = 1 ∧
      coeffNorm (j*D+w*H) < 1 / c := by
  let x := coeffNorm D + coeffNorm H
  have hx : 0 < x := lt_of_le_of_lt (mul_nonneg hc.le (coeffNorm_nonneg _)) he
  refine ⟨C x⁻¹ * D,C x⁻¹ * H,hd.scale _,hh.scale _,?_,?_⟩
  · rw [coeffNorm_scale,coeffNorm_scale,← mul_add,abs_of_pos (inv_pos.mpr hx)]
    exact inv_mul_cancel₀ hx.ne'
  · rw [mul_left_comm j,mul_left_comm w,← mul_add,coeffNorm_scale,abs_of_pos (inv_pos.mpr hx),
      inv_mul_lt_iff₀ hx,← mul_div_assoc,mul_one,lt_div_iff₀ hc,mul_comm]
    exact he

theorem uniformSeparation : UniformSeparation := by
  intro J W a b hj hw hc ha
  by_contra! h
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbad (i : ℕ) : ∃ j w D H : RPoly, coeffNorm (j-J) < ε i ∧ coeffNorm (w-W) < ε i ∧
      grade a D ∧ grade b H ∧ coeffNorm D + coeffNorm H = 1 ∧ coeffNorm (j*D+w*H) < ε i := by
    have hci : (0:ℝ) < i+1 := Nat.cast_add_one_pos i
    obtain ⟨j,w,D,H,hj',hw',hd,hh,he⟩ := h (ε i) (i+1) (one_div_pos.mpr hci) hci
    obtain ⟨D',H',h'⟩ := normalize_relation hci hd hh he
    exact ⟨j,w,D',H',hj',hw',h'⟩
  choose j w D H hj' hw' hd hh h₁ he using hbad
  have hJ := coeffs_of_close (u := j) (p := J) hε (fun i => (hj' i).le)
  have hW := coeffs_of_close (u := w) (p := W) hε (fun i => (hw' i).le)
  have hZ := coeffs_of_close (u := fun i => j i*D i+w i*H i) (p := 0) hε
    (fun i => by rw [sub_zero];exact (he i).le)
  obtain ⟨ψ,E,hψ,he'⟩ := compact_poly D hd zero_lt_one (fun i => by
    linarith [h₁ i,coeffNorm_nonneg (H i)])
  obtain ⟨φ,F,hφ,hf⟩ := compact_poly (H ∘ ψ) (fun i => hh _) zero_lt_one
    (fun i => by simp only [Function.comp_apply];linarith [h₁ (ψ i),coeffNorm_nonneg (D (ψ i))])
  have hT := (hψ.comp hφ).tendsto_atTop
  have hE := he'.along hφ.tendsto_atTop
  have heq : J*E + W*F = 0 := (((hJ.along hT).mul hE.coeffs).add
    ((hW.along hT).mul hf.coeffs)).unique (hZ.along hT) (Eventually.of_forall fun _ => rfl)
  have hu : coeffNorm E + coeffNorm F = 1 := tendsto_nhds_unique
    ((Converges.coeffNorm hE).add (Converges.coeffNorm hf)) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (h₁ (ψ (φ i))).symm))
  obtain ⟨rfl,rfl⟩ := coprime_no_relation hj hw hc ha
    (grade_nat.mpr hE.1) (grade_nat.mpr hf.1) heq
  simp at hu

end CriticalFeedback.Dilation
