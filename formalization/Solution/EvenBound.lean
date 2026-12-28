module

public import Solution.NormMinimum

/-! # A strict scalar obstruction from the Chebyshev determinant -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem S_three_strict : StrictMono (fun i => (S i).eval 3) :=
  strictMono_nat_of_lt_succ fun i => (S_three i).2

theorem mu_three (ha : 1 ≤ a) : 3 ≤ μ a := by
  have hL : 1 ≤ L a := by unfold L;omega
  simpa [S,μ] using S_three_strict.monotone hL

theorem evenBound : EvenBound := by
  intro a j x _ hj hx he
  have hp := (S_three j).1
  have hq := (S_three (j+1)).1
  have hu := (S_three j).2
  rw [Astar,inv_div] at he
  have hy := (div_lt_one hq).mpr hu
  have ht := he.trans_lt hy
  have hd := congrArg (fun p : RPoly => p.eval 3) (S_det j)
  simp only [show S (j+2) = X*S (j+1)-S j from rfl,eval_sub,eval_mul,eval_X,
    eval_pow,eval_one] at hd
  have hb : x*(3-x) ≤ 1 - 1/((S (j+1)).eval 3)^2 := by
    calc
      _ ≤ ((S j).eval 3/(S (j+1)).eval 3)*(3-(S j).eval 3/(S (j+1)).eval 3) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr he)
          (show 0 ≤ 3-x-(S j).eval 3/(S (j+1)).eval 3 by linarith)]
      _ = _ := by field_simp;linarith
  refine ⟨ht,hb,?_⟩
  have hm : (S (j+1)).eval 3 ≤ μ a := S_three_strict.monotone hj
  have hs := pow_lt_one₀ hx.le ht (by decide : (3:ℕ) ≠ 0)
  have h : x^3/(μ a)^2 < 1/((S (j+1)).eval 3)^2 := by
    apply lt_of_lt_of_le (div_lt_div_of_pos_right hs (pow_pos (mu_pos a) 2))
    exact one_div_le_one_div_of_le (pow_pos hq _) (pow_le_pow_left₀ hq.le hm _)
  linarith

end CriticalFeedback.Reflection
