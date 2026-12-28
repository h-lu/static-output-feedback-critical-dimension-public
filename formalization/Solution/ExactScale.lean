module

public import Solution.FiniteLimit

/-! # Equivalence of the two scales when the last allowed coefficient survives -/
public section
noncomputable section
open Polynomial Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Scaled} {l : FiniteData}

theorem iterated.full (h : iterated a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : l.u.natDegree = e.R) :
    l.u.coeff e.R ≠ 0 ∧ ∀ᶠ i in atTop, 0 < (v i).inv := by
  have hn : l.u.coeff e.R ≠ 0 := by
    rw [← hd,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (of_norm_one h.2.2.2.2.2.2.1)
  refine ⟨hn,?_⟩
  filter_upwards [(h.2.2.2.1.coeffs e.R).eventually_ne hn] with i hi
  apply (h.2.1 i).2.nonnegative.lt_of_ne
  intro he
  have hh := (h.2.1 i).2.zero ha he.symm
  exact hi (coeff_eq_zero_of_natDegree_lt (hh.trans_lt
    (by have := (indexArithmetic a e ha hg).2.1;omega)))

theorem norm_of_ratio {x y : ℕ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : Tendsto (fun i => x i / y i) atTop (𝓝 a)) : IsBigO atTop y x := by
  apply isBigO_of_div_tendsto_nhds _ _ (h.inv₀ ha |>.congr' ?_)
  · filter_upwards [h.eventually_ne ha] with i hi
    exact fun he => (hi (by rw [he,zero_div])).elim
  exact Eventually.of_forall fun _ => inv_div _ _

theorem exactScale : ExactScale := by
  intro a e M y χ ρ v l ha hg hm hr h hd
  obtain ⟨hn,hp⟩ := h.full ha hg hd
  let V i := recover a e (v i)
  let n i := (V i).normN a e (-1)
  let t i := (ρ i)^e.g * (V i).core.T e a (-1) (ρ i)
  let c i := (V i).high a e (-1) (e.g+1)
  have hv : ∀ᶠ i in atTop, (V i).ok a e y χ (ρ i) (-1) ∧ normalize a e (-1) (V i) = v i :=
    hp.mono fun i hi => (h.2.1 i).2.recovered ha hg hi
  have hu : PolyLimit (e.s₀+K₀ a) (fun i => (normalize a e (-1) (V i)).u) l.u :=
    h.2.2.2.1.congr (hv.mono fun i hi => congrArg Scaled.u hi.2.symm)
  have hc : Tendsto (fun i => c i / n i) atTop (𝓝 (l.u.coeff e.R)) := by
    apply (hu.coeffs e.R).congr'
    exact Eventually.of_forall fun i => by
      rw [show e.R = e.s₀+(e.g+1) by have := (indexArithmetic a e ha hg).2.1;omega]
      exact normalize_high a e (-1) (V i) (e.g+1)
  obtain ⟨B,hB,hb⟩ := high_estimate ha hg hm hr (Nat.le_succ e.g) le_rfl
  obtain ⟨D,_,hu'⟩ := reflected_scale_bound ha hg hm hr
  have ht : ∀ᶠ i in atTop, 0 < n i ∧ t i ≤ D*n i := by
    filter_upwards [hv,h.1.eventually hu'] with i hi ht using ht _ hi.1
  have hs : IsBigO atTop c t := by
    apply IsBigO.of_bound B
    filter_upwards [hv,h.1.eventually hb] with i hi hs
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (hs _ hi.1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB.le)
  have hk : IsBigO atTop t n := by
    apply IsBigO.of_bound D
    filter_upwards [ht] with i hi
    have he : 0 ≤ t i := mul_nonneg (pow_nonneg (h.2.1 i).1.le _)
      (mul_nonneg (Dilation.coeffNorm_nonneg _) (sq_nonneg _))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hi.1,abs_of_nonneg he];exact hi.2
  exact ⟨hp,h.1,(hv.and ht).mono (fun i hi => ⟨(h.2.1 i).1,hi.1.1,hi.2.1⟩),
    (norm_of_ratio hn hc).trans hs,hk,h.2.2.1,hu,hc,hn⟩

end CriticalFeedback.Reflection
