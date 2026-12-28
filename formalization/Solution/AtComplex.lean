module

public import Solution.ScaleData
public import Solution.NodeScaleError

/-! # Complex evaluations of the reciprocal chart -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {q f : RPoly} {x : ℂ} {t : ℝ} {V : Chart}

theorem atC_map (q : RPoly) (x : ℂ) : (q.map Complex.ofRealHom).eval x = atC q x :=
  eval_map _ _

theorem atC_mul (q f : RPoly) (x : ℂ) : atC (q*f) x = atC q x * atC f x :=
  eval₂_mul _ _

theorem atC_add (q f : RPoly) (x : ℂ) : atC (q+f) x = atC q x + atC f x :=
  eval₂_add _ _

theorem atC_sub (q f : RPoly) (x : ℂ) : atC (q-f) x = atC q x - atC f x :=
  eval₂_sub _

theorem atC_C (t : ℝ) (x : ℂ) : atC (C t) x = t := eval₂_C _ _

theorem atC_Xpow (n : ℕ) (x : ℂ) : atC (X^n) x = x^n := eval₂_X_pow _ _

theorem atC_sum {ι : Type} (s : Finset ι) (q : ι → RPoly) (x : ℂ) :
    atC (∑ i ∈ s, q i) x = ∑ i ∈ s, atC (q i) x := eval₂_finsetSum _ _ _ _

theorem atC_real (q : RPoly) (t : ℝ) : atC q t = q.eval t :=
  eval₂_at_apply Complex.ofRealHom t

theorem atC_zero (q : RPoly) : atC q 0 = q.coeff 0 := eval₂_at_zero _

theorem atC_neg (q : RPoly) (x : ℂ) : atC (negArg q) x = atC q (-x) := by
  rw [atC,negArg,eval₂_comp,eval₂_neg,eval₂_X]
  rfl

theorem atC_dilate (t : ℝ) (q : RPoly) (x : ℂ) :
    atC (dilate t q) x = atC q (t*x) := by
  rw [atC,dilate,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
  rfl

theorem atC_of_dvd (hd : q ∣ f) (hz : atC q x = 0) : atC f x = 0 := by
  obtain ⟨p,rfl⟩ := hd
  rw [atC_mul,hz,zero_mul]

theorem atC_divided_mul (q : RPoly) (x : ℂ) (t : ℝ) :
    (x-t)*atC (divided q t) x = q.eval t - atC q x := by
  have he := congrArg (fun p => atC p x) (divided_mul q t)
  simpa only [atC_mul,atC_sub,atC_C,show atC X x = x from eval₂_X _ _] using he

@[expose] def phase (a : ℕ) (e : Grades) : ℝ :=
  (-1:ℝ)^((e.s₀:ℤ)-1-2*(e.M a:ℤ))

theorem phase_ne (a : ℕ) (e : Grades) : phase a e ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

theorem Core.at_pair (X₀ : Core) (hz : atC (X₀.barD e a (-1)) x = 0) :
    atC (X₀.H e a (-1)) x = 0 ∧ atC (X₀.H e a (-1)) (-x) = 0 := by
  simp only [Core.H,atC_mul,dil_minus,atC_neg,neg_neg,hz,mul_zero,zero_mul,and_self]

theorem Chart.at_infinity (hv : V.ok a e y χ t (-1))
    (hz : atC (V.core.barD e a (-1)) x = 0) :
    let P := V.bigPi a e y χ t (-1)
    (phase a e : ℂ) * atC P x * atC P (-x) * atC (V.core.barW e) x =
      V.β * atC (V.core.barY e a (-1)) x := by
  have he := atC_of_dvd hv.2.2.2.1 hz
  rw [atC_sub,sub_eq_zero] at he
  simpa only [phase,atC_mul,atC_C,inv_neg,inv_one,dil_minus,atC_neg] using he

end CriticalFeedback.Reflection
