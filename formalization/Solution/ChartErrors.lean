module

public import Solution.DividedLimit

/-! # One divided difference sum gives both coefficient errors -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a i : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}
  {x : Core} {v : Chart} {ρ lam : ℝ}

theorem Core.ok.H_bound (hx : x.ok e) (ha : 1 ≤ a) (lam : ℝ) :
    (x.H e a lam).natDegree ≤ e.g+e.M a+e.M a := by
  have hd : (x.barD e a lam).natDegree ≤ e.M a :=
    natDegree_reflect_le.trans (max_le le_rfl (hx.D_bound ha lam))
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_reflect_le.trans (max_le le_rfl hx.c_bound)) hd)) ((dil_degree _ _).trans hd))

@[expose] def chartErr (a : ℕ) (y χ : Weights a) (ρ : ℝ) (H : RPoly) :=
  dividedSum a y (fun i => χ i*y i^K₀ a) ρ H

theorem chartErr_coeff (a : ℕ) (y χ : Weights a) (ρ : ℝ) (H : RPoly) (k : ℕ) :
    ρ^(K₀ a) * (chartErr a y χ ρ H).coeff k =
      ∑ i, χ i * ((ρ*y i)^(K₀ a) * (divided H (ρ*y i)).coeff k) := by
  rw [chartErr,dividedSum,finsetSum_coeff,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul,mul_pow]
  ring

theorem high_error (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ)
    (hv : v.ok a e y χ ρ lam) (hi : 1 ≤ i) (hk : i ≤ K₀ a) :
    let H := v.core.H e a lam
    v.high a e lam i - ρ^(i-1) * applyMom a M (X^(i-1) * dilate ρ H) =
      ρ^(K₀ a) * (chartErr a y χ ρ H).coeff (K₀ a-i) := by
  intro H
  have hd : (X^(i-1)*dilate ρ H).natDegree ≤ 40*d a := by
    have hh : H.natDegree ≤ e.g+e.M a+e.M a := hv.1.H_bound ha lam
    have hm := hg.mom ha
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have ht := dil_degree ρ H
    unfold K₀ at hk
    omega
  rw [hv.2.2.2.2.2.2 i hi hk,hr.2.2 _ hd,chartErr_coeff,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [divided_trunc,eval_mul,eval_X_pow,eval_dilate]
  change χ j * (ρ*y j)^(i-1) * (H.eval (ρ*y j) + (ρ*y j)^(K₀ a-i+1) * _) - _ = _
  rw [mul_add,← mul_assoc,← mul_assoc, mul_assoc (χ j) ((ρ*y j)^(i-1)) ((ρ*y j)^(K₀ a-i+1)),← pow_add,
    show i-1+(K₀ a-i+1) = K₀ a by omega]
  simp only [mul_pow,H]
  ring

theorem low_error (hv : v.ok a e y χ ρ lam) (hi : i ≤ e.s₀) :
    (truncation e.s₀ (v.scaled a e lam) - reflect e.s₀ v.π₀).coeff i =
      ρ^(K₀ a) * (chartErr a y χ ρ (v.core.H e a lam)).coeff (K₀ a+(e.s₀-i)) := by
  rw [coeff_sub,trunc_coeff,ite_eq_left hi,low_law hv hi,chartErr_coeff]

theorem norm_of_coeff {B : ℝ} (hb : 0 ≤ B) {p : RPoly} (hp : p.natDegree ≤ i)
    (h : ∀ j ≤ i, |p.coeff j| ≤ B) :
    coeffNorm p ≤ Real.sqrt (i+1:ℝ) * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [coeffNorm_sq hp,mul_pow,Real.sq_sqrt (by positivity)]
  have ht := sum_le_card_nsmul (range (i+1)) (fun j => p.coeff j * p.coeff j) (B^2)
    (fun j hj => by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h _ (Nat.le_of_lt_succ (mem_range.mp hj))) _)
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
  exact ht

end CriticalFeedback.Reflection
