module

public import Solution.TriangularIdentity

/-! # Divided differences, their coefficient tails and the node rule -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {F : Type} [Field F]

@[expose] def coeffTail (p : Polynomial F) (k : ℕ) :=
  ∑ i ∈ range (p.natDegree+1), if k < i then C (p.coeff i)*X^(i-1-k) else 0

theorem coeff_tail (p : Polynomial F) (k j : ℕ) :
    (coeffTail p k).coeff j = p.coeff (j+k+1) := by
  rw [coeffTail,finsetSum_coeff,sum_eq_single (j+k+1)]
  · rw [ite_eq_left (by omega),coeff_C_mul_X_pow,ite_eq_left (by omega)]
  · intro i _ hi
    split
    · rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
    rw [coeff_zero]
  intro h
  rw [mem_range] at h
  rw [ite_eq_left (by omega),coeff_C_mul_X_pow,ite_eq_left (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega)]

theorem tail_degree (p : Polynomial F) (k : ℕ) :
    (coeffTail p k).natDegree ≤ p.natDegree-1-k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_tail,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem tail_zero {p : Polynomial F} {k : ℕ} (h : p.natDegree ≤ k) : coeffTail p k = 0 := by
  ext j
  rw [coeff_tail,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem tail_step (p : Polynomial F) (k : ℕ) :
    coeffTail p k = X*coeffTail p (k+1)+C (p.coeff (k+1)) := by
  ext j
  cases j with
  | zero => rw [coeff_tail,zero_add,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero]
  | succ j =>
    rw [coeff_tail,coeff_add,coeff_X_mul,coeff_tail,coeff_C_succ,add_zero,
      show j+1+k=j+(k+1) by omega]

theorem tail_divided (p : Polynomial F) (x : F) (k : ℕ) :
    (divided p x).coeff k = -(coeffTail p k).eval x := by
  have base (i : ℕ) (hi : p.natDegree < i) :
      (divided p x).coeff i = -(coeffTail p i).eval x := by
    rw [tail_zero hi.le,eval_zero,neg_zero,coeff_eq_zero_of_natDegree_lt
      ((divided_degree _ _).trans_lt (by omega))]
  rcases le_or_gt k (p.natDegree+1) with hk|hk
  · refine Nat.decreasingInduction (motive := fun i _ =>
        (divided p x).coeff i = -(coeffTail p i).eval x) ?_
        (base _ (Nat.lt_succ_self _)) hk
    intro i _ hi
    have he := divided_next p x i
    rw [hi] at he
    rw [tail_step,eval_add,eval_mul,eval_C,eval_X]
    linear_combination he
  exact base _ (by omega)

theorem piStar_coeff (a : ℕ) (N : Moments F a) (p : Polynomial F) (k : ℕ) :
    (piStar a N p).coeff k = -applyMom a N (coeffTail p k) := by
  change (-∑ i : Fin (40*d a+1), C (N i)*coeffTail p i.val).coeff k = _
  simp only [coeff_neg,finsetSum_coeff,coeff_C_mul,coeff_tail,applyMom]
  exact congrArg Neg.neg (sum_congr rfl fun i _ => by rw [add_comm k i.val])

theorem dividedDifference : DividedDifference := by
  intro a M y χ H hr hh
  ext k
  rw [piStar_coeff,hr.2.2 _ ((tail_degree H k).trans (by omega)),finsetSum_coeff]
  simp only [coeff_C_mul,tail_divided,mul_neg,sum_neg_distrib]

end CriticalFeedback.Reflection
