module

public import Solution.OddHigh

/-! # Strict positivity on the whole interval of Chebyshev ratios -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

variable {m F Z B θ v : ℝ}

theorem strict_expand (hm : 3 ≤ m) (hz : 5/2 < Z) (hf : F = m^2*Z*(Z-1))
    (B θ v : ℝ) :
    strictExpr m F Z B θ v / m =
      v^2+(6+F+θ*(Z-1)+B^2-m*(Z+1)*B)*v +
      ((F+3+θ*(Z-1))*B^2 - (m*(F+3+θ*(Z+1)*(Z-1))+1/m)*B +
        (F+3)^2+(3*θ-1)*(Z-1)) := by
  have hn : 0 < m := by linarith
  have ht : 0 < Z-1 := by linarith
  rw [hf,strictExpr,oddK]
  field_simp
  ring

theorem strict_linear (hz : 5/2 < Z) (hf : F = m^2*Z*(Z-1))
    (hθ : 0 ≤ θ) (B : ℝ) : 0 < 6+F+θ*(Z-1)+B^2-m*(Z+1)*B := by
  have ht : 0 < Z-1 := by linarith
  have hx : 0 ≤ 4*Z*(Z-1)-(Z+1)^2 := by nlinarith
  have h := mul_nonneg (sq_nonneg m) hx
  rw [hf]
  nlinarith [sq_nonneg (2*B-m*(Z+1)),mul_nonneg hθ ht.le]

theorem strict_square {A L : ℝ} (ha : 0 < A) (hl : 0 ≤ L)
    (hu : L ≤ 2*m*A) (B : ℝ) : -m^2*A ≤ A*B^2-L*B := by
  rcases le_total B 0 with h|h
  · rw [neg_mul]
    exact (neg_nonpos.mpr (mul_nonneg (sq_nonneg m) ha.le)).trans
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hl h).trans (mul_nonneg ha.le (sq_nonneg _))))
  nlinarith [mul_le_mul_of_nonneg_right hu h,mul_nonneg ha.le (sq_nonneg (B-m))]

theorem strict_constant (hm : 3 ≤ m) (hz : 5/2 < Z) (hf : F = m^2*Z*(Z-1))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (B : ℝ) :
    0 < (F+3+θ*(Z-1))*B^2 - (m*(F+3+θ*(Z+1)*(Z-1))+1/m)*B +
      (F+3)^2+(3*θ-1)*(Z-1) := by
  have hp : 0 < m := by linarith
  have hw : 0 < Z-1 := by linarith
  have hZ : 0 < Z+1 := by linarith
  have h9 : 9 ≤ m^2 := by nlinarith
  have ht : (Z+1)*(Z-1) ≤ F := by
    rw [hf]
    have h := mul_le_mul_of_nonneg_right h9 (by linarith : 0 ≤ Z)
    exact mul_le_mul_of_nonneg_right (by linarith) hw.le
  have hu : m^2 ≤ F := by
    rw [hf,mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  have ha : 0 < F+3 := by linarith
  have hl : m*(F+3+θ*(Z+1)*(Z-1))+1/m ≤ 2*m*(F+3) := by
    have h : θ*(Z+1)*(Z-1) ≤ F := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_pos hZ hw).le hθ').trans ht
    have h' : 1/m ≤ 3*m := (div_le_iff₀ hp).mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  have hL := strict_square ha (by positivity) hl B
  have hbase : 0 < (F+3)^2 - m^2*(F+3) - (Z-1) := by
    nlinarith [mul_le_mul_of_nonneg_right hu ha.le]
  have hh := mul_nonneg hθ hw.le
  nlinarith [mul_nonneg hh (sq_nonneg B)]

theorem strict_positive (hm : 3 ≤ m) (hz : 5/2 < Z) (hf : F = m^2*Z*(Z-1))
    (hv : 0 ≤ v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (B : ℝ) :
    0 < strictExpr m F Z B θ v := by
  rw [← div_pos_iff_of_pos_right (by linarith : 0 < m)]
  rw [strict_expand hm hz hf]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (mul_nonneg (strict_linear hz hf hθ B).le hv))
    (strict_constant hm hz hf hθ hθ' B)

end CriticalFeedback.Reflection
