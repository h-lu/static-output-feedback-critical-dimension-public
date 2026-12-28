module

public import Solution.FirstRatio

/-! # Interpolation of the last row in its dilation parameter -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n k l a K r : ℕ} {H : Generators n} {q : ℝ}

theorem eq_prod_of_roots (f : ℕ → ℝ) (hf : Function.Injective f) {p : RPoly}
    (hp : p.natDegree ≤ l) (hz : ∀ i < l, p.eval (f i) = 0) :
    p = C (p.coeff l) * ∏ i ∈ range l, (X-C (f i)) := by
  have hd : (∏ i ∈ range l, (X-C (f i))).natDegree = l := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  apply eq_of_degree_sub_lt_of_eval_finset_eq ((range l).image f)
  · rw [card_image_of_injective _ hf,card_range,degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub,coeff_C_mul]
    rcases hm.eq_or_lt with rfl|hle
    · have he := (monic_prod_X_sub_C f (range l)).coeff_natDegree
      rw [hd] at he
      rw [he,mul_one,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hle),
      coeff_eq_zero_of_natDegree_lt (hd.le.trans_lt hle),mul_zero,sub_self]
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  rw [hz i (mem_range.mp hi),eval_mul,eval_prod,
    prod_eq_zero hi (by rw [eval_sub,eval_X,eval_C,sub_self]),mul_zero]

theorem ratio_eval (hq : validQ q) (hl : l ≤ K) (c : ℕ → ℝ)
    (hb : ∀ j < K-l, c j = 0)
    (hz : ∀ i < l, ∑ j ∈ range (K+1), (q^(i+1))^j*c j = 0) :
    ∑ j ∈ range (K+1), c j = c K * ∏ i ∈ range l, (1-q^(i+1)) := by
  let p : RPoly := ∑ j ∈ range (K+1), C (c j)*X^j
  have hc : ∀ j ≤ K, p.coeff j = c j := by
    intro j hj
    simp [p,hj]
  have hp : p.natDegree ≤ K := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi)))
  obtain ⟨P,hP⟩ : X^(K-l) ∣ p := X_pow_dvd_iff.mpr fun j hj => (hc _ (by omega)).trans (hb _ hj)
  have hd : P.natDegree ≤ l := by
    have h := grade_nat.mpr hp
    rw [hP] at h
    exact grade_nat.mp (h.strip.mono (by omega))
  have he (t : ℝ) : t^(K-l)*P.eval t = ∑ j ∈ range (K+1), t^j*c j := by
    rw [← eval_X_pow,← eval_mul,← hP]
    rw [show p = _ from rfl,eval_finsetSum]
    exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_C,eval_X_pow,mul_comm]
  have ht := eq_prod_of_roots (fun i => q^(i+1))
    (fun i j hij => Nat.succ.inj (hq.powers hij)) hd fun i hi =>
      (mul_eq_zero.mp ((he _).trans (hz i hi))).resolve_left
        (pow_ne_zero _ (pow_ne_zero _ hq.ne))
  have hn := hc K le_rfl
  rw [hP] at hn
  have htop : P.coeff l = c K := by
    rw [← coeff_X_pow_mul P (K-l) l,show l+(K-l) = K by omega,hn]
  have h1 := he 1
  rw [ht,htop,eval_mul,eval_C,eval_prod] at h1
  simpa using h1.symm

theorem dil_last_coeff (hn : n = k+l+1) (hg : gradeV K H.G) (t : ℝ) (r : ℕ) :
    (baseMat k l 0 q (nextG q H) (dil t H.G)).det.coeff r =
      ∑ j ∈ range (K+1), t^j *
        (baseMat k l 0 q (nextG q H) (coeffRow H.G j)).det.coeff r := by
  have he : (baseMat k l 0 q (nextG q H) (dil t H.G)).det =
      ∑ j ∈ range (K+1), C (t^j) *
        (baseMat k l 0 q (nextG q H) (coeffRow H.G j)).det := by
    rw [base_expansion _ hn]
    conv_rhs => arg 2;ext j;rw [base_expansion _ hn,mul_sum]
    rw [sum_comm (s := range (K+1))]
    refine sum_congr rfl fun i _ => ?_
    rw [show dil t H.G i = _ from dilate_expansion t (gradeV_nat.mp hg i),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [coeffRow,scaleV,constV,vCoeff,Function.comp_apply]
    ring
  rw [he,finsetSum_coeff]
  simp only [coeff_C_mul]

end CriticalFeedback.Dilation
