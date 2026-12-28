module

public import Solution.CenterTest

/-! # Positive weights and the step from one derivative to the next -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {Z Y : Vec (layout d).n} {π j : ℕ} {w : Fin (ell d) → ℝ}

theorem weight_pos (hd : d.valid) {z : ℝ} (hw : z < -1/4) (hz : (E₀ d).eval z = 0) :
    0 < sign d.e / ((derivative (E₀ d)).eval z * (V₀ d).eval z) := by
  have hn := center_nonzero hd hz
  obtain ⟨he,hr⟩ := center_ratio hd hz
  have h : 0 < sign d.e * ((V₀ d).eval z / (derivative (E₀ d)).eval z) := by
    rw [hr,sign]
    have h₁ : 0 < (d.L:ℝ)+1-d.e := by
      have := hd.L_four
      have := hd.2.2.1
      exact sub_pos.mpr (by exact_mod_cast show d.e < d.L+1 by omega)
    have h₂ : 1+4*z < 0 := by linarith
    have := hd.2.2.1
    rw [← mul_div_assoc,mul_neg,← mul_assoc,← mul_pow]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg
      (pow_pos (by linarith : 0 < -1*z) _) h₂)) h₁
  convert div_pos h (sq_pos_of_ne_zero hn) using 1
  field_simp

theorem square_grade (hd : d.valid) (hc : d.centered) (hj : ((layout d).g-1)/2 ≤ j) :
    let s := layout d
    (↑(s.h/2:ℕ):ℤ)+↑(s.dG/2:ℕ)-2*↑(j+1:ℕ) ≤ (ell d:ℤ)-1 := by
  obtain ⟨k,hk⟩ := odd_g hd hc
  have ht := (parity_ell hd hc).1
  have := hd.2.2.1
  have hg := dG_eq hd
  have hl := L_grade hd
  change d.L+(layout d).g = _ at hl
  dsimp only
  omega

theorem kills_step (hd : d.valid) (hc : d.centered)
    (hu : gradeV (layout d).h Z) (hg : gradeV (layout d).dG Y)
    (hw : Function.Injective w) (hz : ∀ i, w i < -1/4 ∧ (E₀ d).eval (w i) = 0)
    (hj : ((layout d).g-1)/2 ≤ j)
    (hk : kills (part 0 Z) (part 1 Z) (part π Y) (j+1))
    (he : let T := deriv (part π Y) j
          nodalMean (E₀ d) (V₀ d) w (test (variation (part 0 Z) (part 1 Z)) T (deriv T 1)) = 0) :
    applyV (part 0 Z) (deriv (part π Y) (j+1)) = 0 ∧
    applyV (part 1 Z) (deriv (part π Y) (j+1)) = 0 := by
  let r i := sign d.e / ((derivative (E₀ d)).eval (w i) * (V₀ d).eval (w i))
  have hr (i) : w i < 0 ∧ 0 < r i := ⟨(hz i).1.trans (by norm_num),
    weight_pos hd (hz i).1 (hz i).2⟩
  have hb := square_grade hd hc hj
  apply weightedSquare _ _ _ _ _ hw hr
  · exact (factorialSaving _ _ _ _ _ _ (hu.part 0) (hg.part π) (fun i hi => (hk i hi).1)).mono hb
  · exact (factorialSaving _ _ _ _ _ _ (hu.part 1) (hg.part π) (fun i hi => (hk i hi).2)).mono hb
  have ht := hk j (Nat.lt_succ_self j)
  dsimp only at he
  rw [derivativeSquare _ _ _ _ ht.1 ht.2,← deriv_succ,nodalMean] at he
  simp only [eval_sub,eval_pow,eval_mul,eval_X] at he
  refine Eq.trans ?_ ((congrArg (sign d.e * ·) he).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by unfold r;ring

end CriticalFeedback.Dilation.Centered
