module

public import Solution.AtComplex

/-! # Convergence of divided differences with coinciding arguments included -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {z w : ℕ → ℂ} {α : ℂ} {P : ℕ → RPoly} {p : RPoly} {n : ℕ}

theorem divided_diagonal (p : CPoly) (x : ℂ) :
    (-divided p x).eval x = (derivative p).eval x := by
  have h := congrArg (fun q : CPoly => (derivative q).eval x) (divided_mul p x)
  simp only [derivative_mul,derivative_sub,derivative_C,derivative_X,sub_zero,one_mul,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_neg,zero_sub] at h
  rw [eval_neg,h,neg_neg]

theorem diffQuot_eval (p : RPoly) (x y : ℂ) :
    diffQuot p x y = (-divided (p.map Complex.ofRealHom) y).eval x := by
  rw [diffQuot]
  split
  next he =>
    subst y
    rw [divided_diagonal,derivative_map,atC_map]
  next he =>
    have hh := congrArg (fun q : CPoly => q.eval x)
      (divided_mul (p.map Complex.ofRealHom) y)
    simp only [eval_mul,eval_sub,eval_X,eval_C,atC_map] at hh
    rw [div_eq_iff (sub_ne_zero.mpr he),eval_neg]
    linear_combination hh

theorem diffQuot_limit (hp : PolyLimit n P p) (hz : Tendsto z atTop (𝓝 α))
    (hw : Tendsto w atTop (𝓝 α)) :
    Tendsto (fun i => diffQuot (P i) (z i) (w i)) atTop (𝓝 (atC (derivative p) α)) := by
  have he := ((CLimit.of_real (hp.raise (Nat.le_succ n))).remove hw).eval hz
  rw [divided_diagonal,derivative_map,atC_map] at he
  simpa only [diffQuot_eval] using he

theorem diffQuot_sub (p : RPoly) (x y : ℂ) :
    (x-y)*diffQuot p x y = atC p x - atC p y := by
  rw [diffQuot]
  split
  next he => simp [he]
  next he => exact mul_div_cancel₀ _ (sub_ne_zero.mpr he)

theorem diffQuot_bound {r : ℕ → ℝ} (hp : PolyLimit n P p)
    (hz : Tendsto z atTop (𝓝 α)) (hw : Tendsto w atTop (𝓝 α))
    (hd : atC (derivative p) α ≠ 0)
    (he : IsBigO atTop (fun i => atC (P i) (z i) - atC (P i) (w i)) r) :
    IsBigO atTop (fun i => z i - w i) r := by
  have ht := diffQuot_limit hp hz hw
  have hh := he.mul ((ht.inv₀ hd).isBigO_one ℝ)
  refine hh.congr' ?_ (Eventually.of_forall fun _ => mul_one _)
  filter_upwards [ht.eventually_ne hd] with i hi
  rw [← diffQuot_sub,mul_inv_cancel_right₀ hi]

theorem ofReal_bound {f g : ℕ → ℝ} (h : IsBigO atTop f g) :
    IsBigO atTop (fun i => (f i:ℂ)) g := by
  obtain ⟨B,hb⟩ := h.bound
  exact IsBigO.of_bound B (by simpa only [Complex.norm_real] using hb)

theorem power_bound (ρ : ℕ → ℝ) (n : ℕ) :
    IsBigO atTop (fun i => (ρ i:ℂ)^n) (fun i => (ρ i)^n) := by
  simpa only [Complex.ofReal_pow] using ofReal_bound (isBigO_refl (fun i => (ρ i)^n) atTop)

end CriticalFeedback.Reflection
