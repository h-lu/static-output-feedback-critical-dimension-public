module

public import Solution.Lowering
public import Support.Finite

/-! # The shifted semicircle average on the two imaginary branches -/
public section
noncomputable section
open Polynomial Finset MeasureTheory
namespace CriticalFeedback.Reflection

@[expose] def meetMap : RPoly →ₗ[ℝ] ℝ where
  toFun := meet
  map_add' p q := by rw [meet,evenPart_add];exact map_add shiftedMap _ _
  map_smul' c p := by
    change meet (c • p) = _
    rw [meet,smul_eq_C_mul,evenPart_C_mul,← smul_eq_C_mul]
    exact map_smul shiftedMap _ _

theorem meet_add (p q : RPoly) : meet (p+q) = meet p + meet q := map_add meetMap p q
theorem meet_sub (p q : RPoly) : meet (p-q) = meet p - meet q := map_sub meetMap p q
theorem meet_neg (p : RPoly) : meet (-p) = -meet p := map_neg meetMap p
theorem meet_zero : meet 0 = 0 := map_zero meetMap
theorem meet_scale (c : ℝ) (p : RPoly) : meet (C c*p) = c * meet p := by
  rw [C_mul'];exact map_smul meetMap c p
theorem meet_sum {ι : Type} (s : Finset ι) (f : ι → RPoly) :
    meet (∑ i ∈ s, f i) = ∑ i ∈ s, meet (f i) := map_sum meetMap f s

theorem eval_pair (f : RPoly) (t : ℂ) :
    f.eval₂ Complex.ofRealHom t + f.eval₂ Complex.ofRealHom (-t) =
      2 * (evenPart f).eval₂ Complex.ofRealHom (t^2) := by
  have he (z : ℂ) : f.eval₂ Complex.ofRealHom z =
      (evenPart f).eval₂ Complex.ofRealHom (z^2) + z*(oddPart f).eval₂ Complex.ofRealHom (z^2) := by
    conv_lhs => rw [parts_eq f]
    simp only [eval₂_add,eval₂_mul,eval₂_X,sqSub,eval₂_comp,eval₂_pow]
  rw [he,he,neg_sq]
  ring

theorem meet_average (f : RPoly) :
    meet f = mean (fun u =>
      let t := Complex.I * (Real.sqrt (3-u) : ℂ)
      ((f.eval₂ Complex.ofRealHom t + f.eval₂ Complex.ofRealHom (-t)).re / 2)) := by
  unfold meet shiftedMoment moment mean
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hx : (Complex.I * (Real.sqrt (3-u) : ℂ))^2 = Complex.ofRealHom (u-3) := by
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by linarith [hu.2])]
    simp
  dsimp only
  rw [eval_comp,eval_sub,eval_X,eval_ofNat,eval_pair,hx,eval₂_at_apply]
  simp [Complex.mul_re]

theorem even_norm (f : RPoly) :
    f * negArg f = sqSub ((evenPart f)^2 - X*(oddPart f)^2) := by
  rw [negArg_parts]
  conv_lhs => lhs;rw [parts_eq f]
  rw [sqSub_sub,sqSub_mul,sqSub_X,sqSub_pow,sqSub_pow]
  ring

theorem norm_integrand (f : RPoly) (v : ℝ) :
    (evenPart (f * negArg f)).eval v = (evenPart f).eval v ^ 2 - v*(oddPart f).eval v ^ 2 := by
  rw [even_norm,evenPart_sqSub,eval_sub,eval_mul,eval_pow,eval_pow,eval_X]

theorem meet_nonneg {f : RPoly} (h : ∀ u : ℝ, inside u → 0 ≤ (evenPart f).eval (u-3)) :
    0 ≤ meet f := by
  unfold meet shiftedMoment moment mean
  apply setIntegral_nonneg measurableSet_Ioo
  intro u hu
  dsimp only
  rw [eval_comp,eval_sub,eval_X,eval_ofNat]
  exact mul_nonneg (h u hu) (weight_nonneg _)

theorem integrand_nonneg (f : RPoly) {v : ℝ} (hv : v ≤ 0) :
    0 ≤ (evenPart (f * negArg f)).eval v := by
  rw [norm_integrand]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hv (sq_nonneg _)).trans (sq_nonneg _))

theorem meetSq_nonneg (f : RPoly) : 0 ≤ meetSq f :=
  meet_nonneg fun _ hu => integrand_nonneg f (by linarith [hu.2])

theorem meetSq_pos {f : RPoly} (hf : f ≠ 0) : 0 < meetSq f := by
  apply (meetSq_nonneg f).lt_of_ne
  intro h
  rw [meetSq,meet,even_norm,evenPart_sqSub] at h
  obtain ⟨he,ho⟩ := shifted_square h.symm
  exact hf (by rw [parts_eq f,he,ho];simp)

theorem translate_coeff_top {p : RPoly} {i : ℕ} (hp : p.natDegree ≤ i) (c : ℝ) :
    (p.comp (X-C c)).coeff i = p.coeff i := by
  have h := Dilation.translate_degree p c
  rcases hp.eq_or_lt with hi|hi
  · rw [← hi]
    exact (show (p.comp (X-C c)).coeff p.natDegree = (p.comp (X-C c)).leadingCoeff by
      conv_lhs => rhs;rw [← h]
      rw [coeff_natDegree]).trans (by
        rw [leadingCoeff_comp (by simp),leadingCoeff_X_sub_C,one_pow,mul_one,coeff_natDegree])
  rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),coeff_eq_zero_of_natDegree_lt hi]

theorem meet_hat {p : RPoly} {i : ℕ} (hp : p.natDegree ≤ 2*i) :
    meet (p * hat i) = p.coeff (2*i) := by
  have he := (evenPart_degree p).trans (show p.natDegree / 2 ≤ i by omega)
  have hd : ((evenPart p).comp (X-3)).natDegree ≤ i := by
    rw [← C_ofNat 3,Dilation.translate_degree]
    exact he
  rw [meet,hat_sq,evenPart_mul,evenPart_sqSub,oddPart_sqSub,mul_zero,mul_zero,add_zero,
    shiftedMoment,mul_comp,translated,comp_assoc,add_comp,X_comp]
  simp [ofNat_comp]
  rw [mul_comm,moment_top hd,← C_ofNat 3,translate_coeff_top he,coeff_evenPart]

theorem meet_X_hat {p : RPoly} {i : ℕ} (hi : 1 ≤ i) (hp : p.natDegree ≤ 2*i-1) :
    meet (p * (X*hat i)) = p.coeff (2*i-1) := by
  have hd : (p*X).natDegree ≤ 2*i := natDegree_mul_le.trans (by rw [natDegree_X];omega)
  rw [← mul_assoc,meet_hat hd]
  convert coeff_mul_X p (2*i-1) using 2
  omega

theorem imaginaryMoments : ImaginaryMoments := by
  refine ⟨meet_average,fun _ h => meetSq_pos h,fun i => ⟨fun k hk => ?_,?_⟩,
    fun i hi => ⟨fun k hk => ?_,?_⟩⟩
  · rw [meet_hat (by rw [natDegree_X_pow];omega),coeff_X_pow,ite_eq_right hk.ne']
  · rw [meet_hat (by rw [natDegree_X_pow]),coeff_X_pow,ite_eq_left rfl]
  · rw [meet_X_hat hi (by rw [natDegree_X_pow];omega),coeff_X_pow,ite_eq_right hk.ne']
  · rw [meet_X_hat hi (by rw [natDegree_X_pow]),coeff_X_pow,ite_eq_left rfl]

end CriticalFeedback.Reflection
