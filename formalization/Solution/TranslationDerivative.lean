module

public import Solution.ChangeLists

/-! # Differentiating translations and fixed-grade reversals -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback

theorem CoeffTendsto.neg {ι : Type} {l : Filter ι} {u : ι → RPoly} {p : RPoly}
    (h : CoeffTendsto l u p) : CoeffTendsto l (fun i => -u i) (-p) := by
  intro j
  simp only [coeff_neg]
  exact (h j).neg

theorem derivative_sqSub (p : RPoly) :
    derivative (sqSub p) = 2*X*sqSub (derivative p) := by
  unfold sqSub
  rw [derivative_comp,derivative_X_pow]
  norm_num [map_ofNat]

@[simp] theorem sqSub_two : sqSub 2 = 2 := by
  change expand ℝ 2 2 = _
  rw [map_ofNat]

namespace Dilation.Move

theorem translation_limit (p : RPoly) :
    CoeffTendsto (𝓝[≠] (0:ℝ)) (fun c => p.comp (X+C c)) p := by
  let l := 𝓝[≠] (0:ℝ)
  have h : Converges l p.natDegree (fun _ => p) p :=
    ⟨le_rfl,Eventually.of_forall fun _ => le_rfl,CoeffTendsto.const _ _⟩
  have ht : Tendsto (fun c : ℝ => c) l (𝓝 0) := nhdsWithin_le_nhds
  simpa only [map_zero,add_zero,comp_X] using
    h.substitute ((CoeffTendsto.const _ X).add (CoeffTendsto.scalar ht))

theorem translation_derivative (p : RPoly) :
    CoeffTendsto (𝓝[≠] (0:ℝ)) (fun c => C c⁻¹ * (p.comp (X+C c)-p)) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [C_comp,sub_self,mul_zero,derivative_C]
    exact CoeffTendsto.const _ _
  | add f g hf hg =>
    rw [derivative_add]
    apply (hf.add hg).congr
    exact Eventually.of_forall fun i => by dsimp only;rw [add_comp];ring
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    apply ((h.mul (CoeffTendsto.const _ X)).add (translation_limit (C a*X^n))).congr
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hn : c ≠ 0 := hc
    have he : C c⁻¹*C c = (1:RPoly) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    rw [mul_comp (C a*X^n) X,X_comp]
    linear_combination -((C a*X^n).comp (X+C c))*he

theorem reflect_derivative {p : RPoly} {n : ℕ} (hp : p.natDegree ≤ n) :
    reflect n (derivative p) =
      X*(C (n:ℝ)*reflect n p - X*derivative (reflect n p)) := by
  ext j
  have ht : (reflect n p).natDegree ≤ n := natDegree_reflect_le.trans (max_le le_rfl hp)
  cases j with
  | zero =>
    rw [coeff_reflect,revAt_zero,coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega),
      zero_mul,coeff_X_mul_zero]
  | succ j =>
    rw [coeff_X_mul,coeff_sub,coeff_C_mul,coeff_X_derivative,← sub_mul]
    by_cases h : j+1 ≤ n
    · rw [coeff_reflect,revAt_le h,coeff_derivative,coeff_reflect,revAt_le (by omega),
        show n-(j+1)+1=n-j by omega,Nat.cast_sub (by omega),Nat.cast_succ];ring
    rw [coeff_reflect,revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt
      ((natDegree_derivative_le p).trans_lt (by omega))]
    rcases show j = n ∨ n < j by omega with hj|hj
    · rw [hj,sub_self,zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (ht.trans_lt hj),mul_zero]

end Dilation.Move
end CriticalFeedback
