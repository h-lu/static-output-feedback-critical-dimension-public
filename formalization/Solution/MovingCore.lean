module

public import Solution.DiffQuotLimit

/-! # Triangular identities and limits under the degree hypotheses alone -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {z : ℕ → ℂ} {α : ℂ} {X₀ : Core} {x : ℕ → Core}

@[expose] def Core.degreesAt (x : Core) (e : Grades) :=
  x.h.natDegree ≤ e.ℓ ∧ x.k.natDegree ≤ e.ℓ

theorem Core.degreesAt.dY (hx : X₀.degreesAt e) (ha : 1 ≤ a) :
    (X₀.Y a (-1)).natDegree ≤ e.M a-1 := by
  rw [Grades.M,show r a+1+e.ℓ-1=r a+e.ℓ by omega]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add ((Q_degree ha).le.trans (Nat.sub_le _ _))
      ((dil_degree _ _).trans hx.1))
  exact natDegree_mul_le.trans (Nat.add_le_add (E_degree ha).le ((dil_degree _ _).trans hx.2))

theorem Core.degreesAt.triangle (hx : X₀.degreesAt e) (ha : 1 ≤ a) :
    Esharp a*X₀.barD e a (-1) =
      unitFactor a*X₀.barY e a (-1)+X^(2*r a+1)*hSharp e X₀ := by
  have hd : (X₀.D a (-1)).natDegree ≤ e.M a := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add ((A_degree_le ha).trans (by omega))
        ((dil_degree _ _).trans hx.1))
    exact natDegree_mul_le.trans (Nat.add_le_add (B_degree ha).le ((dil_degree _ _).trans hx.2))
  have h := congrArg (reflect (r a+e.M a)) (triangular_direct ha X₀)
  have h₁ : reflect (r a+e.M a) (B a*X₀.Y a (-1)) = -unitFactor a*X₀.barY e a (-1) := by
    rw [show r a+e.M a=r a+1+(e.M a-1) by have := e.M_pos a;omega,
      reflect_mul _ _ (B_degree ha).le (hx.dY ha),reverse_B ha,barY]
  have h₂ : reflect (r a+e.M a) (negArg X₀.h) = X^(2*r a+1)*hSharp e X₀ := by
    rw [show r a+e.M a=e.ℓ+(2*r a+1) by unfold Grades.M;omega,
      Dilation.reflect_extra (show (negArg X₀.h).natDegree ≤ e.ℓ by
        rw [negArg_degree];exact hx.1),hSharp]
  rw [reflect_add,reflect_mul _ _ (E_degree ha).le hd,h₁,h₂] at h
  rw [Esharp,barD]
  linear_combination h

theorem coreLimit.hk (h : coreLimit e x X₀) : ∀ᶠ i in atTop, (x i).degreesAt e :=
  h.1.2.1.and h.2.1.2.1

theorem coreLimit.reverseY (h : coreLimit e x X₀) (ha : 1 ≤ a) :
    PolyLimit (e.M a-1) (fun i => (x i).barY e a (-1)) (X₀.barY e a (-1)) :=
  CoeffTendsto.in_grade (n := e.M a - 1)
    (((CoeffTendsto.const _ (Q a)).mul
      (Dilation.dilate_limit (tendsto_const_nhds (x := (-1:ℝ))) h.1.coeffs)).sub
      ((CoeffTendsto.const _ (E a)).mul
        (Dilation.dilate_limit (tendsto_const_nhds (x := (-1:ℝ))) h.2.1.coeffs))) (h.hk.mono
          fun _ hi => hi.dY ha) |>.reflect

theorem coreLimit.sharpH (h : coreLimit e x X₀) :
    PolyLimit e.ℓ (fun i => hSharp e (x i)) (hSharp e X₀) :=
  ((negArg_limit h.1.coeffs).in_grade (h.1.2.1.mono
    fun _ hi => (negArg_degree _).le.trans hi)).reflect

theorem scale_to_zero (ht : Tendsto ρ atTop (𝓝[>] 0)) (hz : Tendsto z atTop (𝓝 α)) :
    Tendsto (fun i => (ρ i:ℂ) * z i) atTop (𝓝 0) := by
  simpa only [Complex.ofReal_zero,zero_mul] using
    (tendsto_nhds_of_tendsto_nhdsWithin ht).ofReal.mul hz

theorem unit_limit (ha : 1 ≤ a) (ht : Tendsto ρ atTop (𝓝[>] 0)) (hz : Tendsto z atTop (𝓝 α)) :
    Tendsto (fun i => atC (unitFactor a) ((ρ i:ℂ)*z i)) atTop (𝓝 (μ a:ℂ)) := by
  have h := atC_limit (Converges.constant (unitFactor a)) (scale_to_zero ht hz)
  rw [atC_zero,coeff_zero_eq_eval_zero,unitFactor_zero ha] at h
  exact h

theorem coreLimit.ratioH (hc : coreLimit e (fun i => (v i).core) l.core)
    (ha : 1 ≤ a) (ht : Tendsto ρ atTop (𝓝[>] 0)) (hz : Tendsto z atTop (𝓝 α)) :
    Tendsto (fun i => (z i)^(2*r a+1) * atC (hSharp e (v i).core) (ρ i * z i) /
        atC (unitFactor a) (ρ i*z i)) atTop
      (𝓝 (Complex.ofReal ((hSharp e l.core).eval 0 / μ a) * α^(2*r a+1))) := by
  have hh := atC_limit hc.sharpH (scale_to_zero ht hz)
  rw [atC_zero,coeff_zero_eq_eval_zero] at hh
  have hu := ((hz.pow (2*r a+1)).mul hh).div (unit_limit ha ht hz)
    (Complex.ofReal_ne_zero.mpr (mu_pos _).ne')
  rw [Complex.ofReal_div,div_mul_eq_mul_div,mul_comm (Complex.ofReal _)]
  exact hu

theorem Track.vanish (hz : Track a e ρ v z α) (ha : 1 ≤ a)
    (ht : Tendsto ρ atTop (𝓝[>] 0)) (hc : coreLimit e (fun i => (v i).core) l.core) :
    ∀ᶠ i in atTop, oddExpression a e (v i) (ρ i) (z i) = 0 := by
  filter_upwards [hz.2,hc.hk,(unit_limit ha ht hz.1).eventually_ne
    (Complex.ofReal_ne_zero.mpr (mu_pos a).ne')] with i hi hx hn
  have he := congrArg (fun p => atC p (ρ i * z i)) (hx.triangle ha)
  simp only [atC_mul,atC_add,atC_Xpow,hi,mul_zero] at he
  dsimp only [oddExpression]
  apply (mul_eq_zero.mp (show atC (unitFactor a) (ρ i * z i) * _ = 0 from ?_)).resolve_left hn
  rw [mul_add,mul_div_cancel₀ _ hn]
  exact he.symm

theorem Track.Y_bound (hz : Track a e ρ v z α) (ha : 1 ≤ a)
    (ht : Tendsto ρ atTop (𝓝[>] 0)) (hc : coreLimit e (fun i => (v i).core) l.core) :
    IsBigO atTop (fun i => atC ((v i).core.barY e a (-1)) (ρ i * z i))
      (fun i => (ρ i)^(2*r a+1)) := by
  have hb := (power_bound ρ (2*r a+1)).mul ((hc.ratioH ha ht hz.1).neg.isBigO_one ℝ)
  refine hb.congr' ?_ (Eventually.of_forall fun _ => mul_one _)
  filter_upwards [hz.vanish ha ht hc] with i hi
  dsimp only [oddExpression] at hi
  rw [mul_pow] at hi
  linear_combination -hi

end CriticalFeedback.Reflection
