module

public import Solution.LoweringBasis

/-! # Simultaneous expansion of the polynomial and its lowering -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection

@[expose] def TExpansion (a : ℕ) (e : Grades) (Y Z : RPoly) : Prop :=
  ∃ c : ℕ → ℝ, (∀ i, c i ≠ 0 → firstIndex a e i ≤ i ∧ i < e.M a) ∧
    Y = ∑ i ∈ range (e.M a), C (c i)*T i ∧ Z = ∑ i ∈ range (e.M a), C (c i)*lowerT i

namespace TExpansion
variable {a i k : ℕ} {e : Grades} {Y Z U V : RPoly}

theorem basic (h : firstIndex a e i ≤ i) (hi : i < e.M a) : TExpansion a e (T i) (lowerT i) := by
  refine ⟨fun j => if j = i then 1 else 0,fun j hj => ?_,?_,?_⟩
  · simp only [ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hj
    exact hj.symm ▸ ⟨h,hi⟩
  · simp [apply_ite C,hi]
  simp [apply_ite C,hi]

theorem zero (a : ℕ) (e : Grades) : TExpansion a e 0 0 :=
  ⟨fun _ => 0,by simp,by simp,by simp⟩

theorem add (h : TExpansion a e Y Z) (g : TExpansion a e U V) : TExpansion a e (Y+U) (Z+V) := by
  obtain ⟨c,hc,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl,rfl⟩ := g
  refine ⟨fun i => c i + b i,fun i hi => ?_,?_,?_⟩
  · by_cases h : c i = 0
    · exact hb i (by simpa [h] using hi)
    exact hc i h
  all_goals simp only [map_add,add_mul,sum_add_distrib]

theorem scale (h : TExpansion a e Y Z) (t : ℝ) : TExpansion a e (C t*Y) (C t*Z) := by
  obtain ⟨c,hc,rfl,rfl⟩ := h
  exact ⟨fun i => t*c i,fun i hi => hc i (right_ne_zero_of_mul hi),
    by simp only [map_mul,mul_sum,mul_assoc],by simp only [map_mul,mul_sum,mul_assoc]⟩

theorem sub (h : TExpansion a e Y Z) (g : TExpansion a e U V) : TExpansion a e (Y-U) (Z-V) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

theorem sum {F G : ℕ → RPoly} (k : ℕ) (h : ∀ j < k, TExpansion a e (F j) (G j)) :
    TExpansion a e (∑ j ∈ range k, F j) (∑ j ∈ range k, G j) := by
  induction k with
  | zero => simpa using zero a e
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h k (by omega))

theorem power (ha : 1 ≤ a) (hg : e.ok a) (hi : Even i)
    (hl : e.p₀ a+k ≤ i) (hu : i+k < e.M a) :
    TExpansion a e (X^k*T i) (X^k*lowerT i) := by
  have hp := (hg.basis_bounds ha).1
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    rw [pow_zero,one_mul,one_mul]
    exact basic (first_even hg ha hi hl) hu
  | one =>
    rw [pow_one,T_next hi,lower_next hi (by omega)]
    exact basic (first_odd hg ha hi hl) hu
  | more k ih _ =>
    have ht := Nat.even_iff.mp hi
    have h₁ := ih (i := i+2) (Nat.even_iff.mpr (by omega)) (by omega) (by omega)
    have h₂ := ih (i := i) hi (by omega) (by omega)
    have h₃ := ih (i := i-2) (Nat.even_iff.mpr (by omega)) (by omega) (by omega)
    rw [pow_add,mul_assoc,mul_assoc (X^k),T_recur hi (by omega),lower_recur hi (by omega),
      mul_add,mul_sub,mul_add,mul_sub,mul_left_comm (X^k) (C 3),mul_left_comm (X^k) (C 3)]
    exact (h₁.sub (h₂.scale 3)).add h₃

theorem polynomial (ha : 1 ≤ a) (hg : e.ok a) (hi : Even i)
    (hl : e.p₀ a+e.ℓ ≤ i) (hu : i+e.ℓ < e.M a)
    (hf : Y.natDegree ≤ e.ℓ) : TExpansion a e (Y*T i) (Y*lowerT i) := by
  rw [Y.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf),sum_mul,sum_mul]
  apply sum
  intro j hj
  have h := power (i := i) (k := j) ha hg hi (by omega) (by omega)
  rw [mul_assoc,mul_assoc]
  exact h.scale _

end TExpansion
end CriticalFeedback.Reflection
