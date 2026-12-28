module

public import Solution.OddBasis

/-! # Normalized odd values on the positive representatives of opposite pairs -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {z w : ℕ → ℂ} {α : ℂ}

@[expose] def scaledOddY (a : ℕ) (e : Grades) (V : Chart) (t : ℝ) :=
  let Y := dilate t (V.core.barY e a (-1))
  C (1/2:ℝ)*(Y-negArg Y)

@[expose] def numQuot (a : ℕ) (e : Grades) (V : Chart) (t : ℝ) (x : ℂ) :=
  x^(2*r a+1) * atC (hSharp e V.core) (t*x) / atC (unitFactor a) (t*x)

theorem odd_expression_eq (a : ℕ) (e : Grades) (V : Chart) (t : ℝ) (x : ℂ) :
    oddExpression a e V t x = atC (V.core.barY e a (-1)) (t*x) +
      (t:ℂ)^(2*r a+1) * numQuot a e V t x := by
  dsimp only [oddExpression,numQuot]
  rw [mul_pow,mul_assoc,mul_div_assoc,mul_div_assoc]

theorem normalized_odd (a : ℕ) (e : Grades) (V : Chart) {t : ℝ} (ht : 0 < t) (x : ℂ) :
    atC (scaledOddY a e V t) x / (t:ℂ)^(2*r a+1) =
      (1/2:ℂ)*((oddExpression a e V t x - oddExpression a e V t (-x)) / (t:ℂ)^(2*r a+1) -
        (numQuot a e V t x - numQuot a e V t (-x))) := by
  simp only [scaledOddY,atC_mul,atC_C,atC_sub,atC_neg,atC_dilate,odd_expression_eq]
  push_cast
  have hh := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

theorem Track.odd_limit (hz : Track a e ρ v z α) (hw : Track a e ρ v w (-α))
    (h : coreLimit e (fun i => (v i).core) l.core) (ha : 1 ≤ a)
    (ht : Tendsto ρ atTop (𝓝[>] 0))
    (hs : IsBigO atTop (fun i => z i+w i) (fun i => (ρ i)^(order a e))) :
    Tendsto (fun i => atC (scaledOddY a e (v i) (ρ i)) (z i) / (ρ i:ℂ)^(2*r a+1)) atTop
      (𝓝 (-Complex.ofReal ((hSharp e l.core).eval 0 / μ a) * α^(2*r a+1))) := by
  let f := fun i => oddExpression a e (v i) (ρ i)
  have he : IsLittleO atTop (fun i => f i (z i)-f i (-z i))
      (fun i => (ρ i:ℂ)^(2*r a+1)) := by
    apply IsLittleO.of_norm_right
    simpa only [← Complex.ofReal_pow,Complex.norm_real] using (hz.odd_small hw h ha ht hs).norm_right
  have hv := (he.tendsto_div_nhds_zero.sub
    ((h.ratioH ha ht hz.1).sub (h.ratioH ha ht hz.1.neg))).const_mul (1/2:ℂ)
  rw [(odd_two_mul_add_one (r a)).neg_pow] at hv
  have hu : ∀ q b : ℂ, (1/2:ℂ)*(0-(q*b-q*(-b))) = -q*b := by intros;ring
  rw [hu] at hv
  refine hv.congr' ?_
  filter_upwards [ht.eventually eventually_mem_nhdsWithin] with i hi
  exact (normalized_odd a e (v i) (show 0 < ρ i from hi) (z i)).symm

open CriticalFeedback.Dilation (dilHom dilHom_C dilHom_def dilHom_mul)

theorem scaledOddY_expand (ha : 1 ≤ a) (hg : e.ok a) (he : Even e.ℓ) {V : Chart} (hv : V.core.ok e)
    {t : ℝ} (ht : 0 < t) :
    ∃ B : Fin e.ℓ → ℝ, scaledOddY a e V t = ∑ k, C (B k)*scaledOdd a e t k := by
  obtain ⟨b,hb⟩ := hv.odd_basis ha hg he
  have hh := congrArg (dilHom t) hb
  simp only [map_mul,map_sub,map_sum,dilHom_C,← dil_minus,← dilHom_def,dilHom_mul] at hh
  refine ⟨fun k => b k*t^(2*k.val+1),?_⟩
  simp only [scaledOddY,← dil_minus,← dilHom_def,dilHom_mul,mul_comm t (-1)]
  refine hh.trans (sum_congr rfl fun k _ => ?_)
  rw [scaledOdd,map_mul,mul_assoc,← mul_assoc (C (t^_)),← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),map_one,one_mul,dilHom_def]

end CriticalFeedback.Reflection
