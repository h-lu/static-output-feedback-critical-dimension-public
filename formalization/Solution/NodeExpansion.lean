module

public import Solution.AtComplex

/-! # Exact expansion through the last surviving moment at a zero of the product -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {V : Chart} {t : ℝ} {x : ℂ}

@[expose] def Chart.block (V : Chart) (a : ℕ) (e : Grades) (y χ : Weights a) (t : ℝ) :=
  C (V.normN a e (-1))⁻¹ * ∑ i, C (χ i) * C ((V.core.H e a (-1)).eval (t*y i)) *
    geomPoly (e.g+1) (t*y i)

theorem Chart.block_degree (V : Chart) (a : ℕ) (e : Grades) (y χ : Weights a) (t : ℝ) :
    (V.block a e y χ t).natDegree ≤ e.g := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [← map_mul]
  exact (natDegree_C_mul_le _ _).trans (geomPoly_degree _ _)

theorem Chart.block_coeff (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ)
    (hx : V.core.ok e) (t : ℝ) {k : ℕ} (hk : k ≤ e.g) :
    (V.block a e y χ t).coeff k = V.weighted a e M t (e.g-k) := by
  rw [block,coeff_C_mul,finsetSum_coeff,weighted_nodes ha hg hr hx t (Nat.sub_le _ _),
    div_eq_mul_inv,mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← map_mul,coeff_C_mul,geomPoly_coeff,ite_eq_left (Nat.lt_succ_of_le hk),Nat.add_sub_cancel]

theorem recovered.block_limit (h : recovered a e y χ ρ v l)
    (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun i => atC ((v i).block a e y χ (ρ i)) (z i)) atTop (𝓝 (l.u.coeff e.R : ℂ)) := by
  let U := truncation e.g (reflect e.g (coeffTail l.u e.s₀))
  have ht : PolyLimit e.g (fun i => (v i).block a e y χ (ρ i)) U := by
    refine ⟨trunc_degree _ _,Eventually.of_forall fun _ => Chart.block_degree ..,fun i => ?_⟩
    unfold U
    rw [trunc_coeff]
    split
    next hi =>
      rw [coeff_reflect,revAt_le hi,coeff_tail,show e.g-i+e.s₀+1=e.s₀+(e.g-i+1) by omega]
      exact (h.weighted ha hg hr (Nat.sub_le e.g i)).congr'
        (h.core.mono fun j hj => (Chart.block_coeff ha hg hr hj (ρ j) hi).symm)
    next hi =>
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
        (coeff_eq_zero_of_natDegree_lt ((Chart.block_degree ..).trans_lt (lt_of_not_ge hi))).symm)
  have he := atC_limit ht hz
  unfold U at he
  rw [atC_zero,trunc_coeff,ite_eq_left (Nat.zero_le _),coeff_reflect,
    revAt_le (Nat.zero_le _),tsub_zero,coeff_tail,show e.g+e.s₀+1=e.R by
      unfold Grades.s₀ Grades.R;omega] at he
  exact he

theorem split_at_root {H : RPoly} (hz : atC H x = 0) (k : ℕ) (t : ℝ) :
    x^k * atC (divided H t) x =
      (t:ℂ)^k * atC (divided H t) x + H.eval t * atC (geomPoly k t) x := by
  have he := congrArg (fun f => atC f x) (splitTerm_alt k H t)
  simpa only [splitTerm,atC_add,atC_mul,atC_Xpow,hz,mul_zero,add_zero,atC_C,Complex.ofReal_pow]
    using he.symm

@[expose] def Chart.remainder (V : Chart) (a : ℕ) (e : Grades) (t y : ℝ) (x : ℂ) : ℂ :=
  ((t:ℂ)*y)^(e.g+1) * atC (divided (V.core.H e a (-1)) (t*y)) x / V.normN a e (-1)

@[expose] def Chart.expanded (V : Chart) (a : ℕ) (e : Grades) (y χ : Weights a)
    (t : ℝ) (x : ℂ) : ℂ :=
  x^(e.g+1)*atC (V.bigPi a e y χ t (-1)) x / V.normN a e (-1)

theorem Chart.expansion (y χ : Weights a) (t : ℝ) (hz : atC (V.core.H e a (-1)) x = 0) :
    V.expanded a e y χ t x =
      x^(e.g+1)*atC (normalize a e (-1) V).π₀ x + atC (V.block a e y χ t) x +
        ∑ i, (χ i:ℂ) * V.remainder a e t (y i) x := by
  simp only [expanded,normalize,block,bigPi,remainder,atC_add,atC_mul,atC_sum,atC_C,
    Complex.ofReal_inv,div_eq_mul_inv]
  rw [mul_add,add_mul,add_assoc]
  congr 1
  · ring
  rw [mul_sum,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (x^_) (χ i:ℂ),split_at_root hz,Complex.ofReal_mul]
  ring

end CriticalFeedback.Reflection
