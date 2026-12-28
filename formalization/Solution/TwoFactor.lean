module

public import Solution.EvenOdd
public import Solution.Positive

/-!
# The even determinant and its first variation

At a negative argument of the squared variable, each summand of the
even factor is a sum of squares with positive weights. This gives the
nonvanishing assertion also when some components vanish.
-/

public section
noncomputable section
open Polynomial

namespace CriticalFeedback
variable {ℓ : ℕ}

theorem sqSub_sum {ι : Type} (s : Finset ι) (f : ι → RPoly) :
    sqSub (∑ i ∈ s, f i) = ∑ i ∈ s, sqSub (f i) :=
  map_sum (expand ℝ 2) _ _

theorem sumsquares_eq_zero {B D : Fin ℓ → RPoly} {w : RPoly}
    (hw : ∀ x : ℝ, x < 0 → 0 < w.eval x)
    (h : (∑ i, (B i ^ 2 + w * D i ^ 2)) = 0) : B = 0 ∧ D = 0 := by
  have he (x : ℝ) (hx : x < 0) (i : Fin ℓ) :
      (B i).eval x = 0 ∧ (D i).eval x = 0 := by
    have hsum := congrArg (eval x) h
    simp only [eval_finsetSum, eval_add, eval_pow, eval_mul, eval_zero] at hsum
    have hwx := hw x hx
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      add_nonneg (sq_nonneg ((B j).eval x))
        (mul_nonneg hwx.le (sq_nonneg ((D j).eval x))))).mp hsum i (Finset.mem_univ _)
    have ht := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg hwx.le (sq_nonneg _))).mp hh
    exact ⟨sq_eq_zero_iff.mp ht.1, sq_eq_zero_iff.mp ((mul_eq_zero.mp ht.2).resolve_left hwx.ne')⟩
  constructor
  · funext i
    exact (B i).eq_zero_of_infinite_isRoot
      ((Set.Iio_infinite (0 : ℝ)).mono fun x hx => (he x hx i).1)
  · funext i
    exact (D i).eq_zero_of_infinite_isRoot
      ((Set.Iio_infinite (0 : ℝ)).mono fun x hx => (he x hx i).2)

namespace Two

theorem evenFactor_eq (h : Fin ℓ → RPoly) :
    evenFactor h = sqSub (∑ i, ((evenPart (h i))^2 + (-X) * (oddPart (h i))^2)) := by
  rw [evenFactor, sqSub_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : sqSub (-X) = -X^2 := (map_neg (expand ℝ 2) X).trans (congrArg Neg.neg sqSub_X)
  rw [negArg_parts, sqSub_add, sqSub_mul, hn, sqSub_pow, sqSub_pow]
  conv_lhs => lhs; rw [parts_eq (h i)]
  ring

theorem evenFactor_ne {h : Fin ℓ → RPoly} (hh : h ≠ 0) : evenFactor h ≠ 0 := by
  rw [evenFactor_eq, Ne, sqSub_eq_zero]
  intro he
  obtain ⟨hb,hd⟩ := sumsquares_eq_zero
    (B := fun i => evenPart (h i)) (D := fun i => oddPart (h i)) (w := -X)
    (by intro x hx; simpa using hx) he
  apply hh
  funext i
  have he' : evenPart (h i) = 0 := congrFun hb i
  have ho' : oddPart (h i) = 0 := congrFun hd i
  rw [parts_eq (h i), he', ho']
  simp

theorem bracket_zero (h f g : RPoly) (M : RPoly → RPoly) :
    bracket (perturb 0 M) (h*f) (h*g) =
      h * negArg h * sqSub (evenPart f * oddPart g - evenPart g * oddPart f) := by
  simp only [bracket, perturb, C_0, zero_mul, add_zero, oddPart_mul,
    sqSub_add, sqSub_sub, sqSub_mul, negArg_parts]
  conv_lhs =>
    lhs; lhs; rw [parts_eq h, parts_eq f]
  conv_lhs =>
    rhs; lhs; rw [parts_eq h, parts_eq g]
  conv_rhs =>
    lhs; lhs; rw [parts_eq h]
  ring

theorem bracket_perturb (M : RPoly → RPoly) (f g : RPoly) (ε : ℝ) :
    bracket (perturb ε M) f g = bracket (perturb 0 M) f g +
      C ε * (bracket (perturb 1 M) f g - bracket (perturb 0 M) f g) := by
  simp only [bracket, perturb, C_0, C_1]
  ring

theorem alternating_perturb (M : RPoly → RPoly) (h : Fin ℓ → RPoly) (f g : RPoly) (ε : ℝ) :
    alternating (perturb ε M) h f g = alternating (perturb 0 M) h f g +
      C ε * (alternating (perturb 1 M) h f g - alternating (perturb 0 M) h f g) := by
  simp only [alternating, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => bracket_perturb _ _ _ _

theorem evenFactorization : EvenFactorization := by
  intro ℓ h f g M
  have he : alternating (perturb 0 M) h f g =
      evenFactor h * sqSub (evenPart f * oddPart g - evenPart g * oddPart f) := by
    rw [alternating, evenFactor, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => bracket_zero _ _ _ _
  refine ⟨evenFactor_ne, he, fun ε => ?_⟩
  have ho : oddPart (alternating (perturb 0 M) h f g) = 0 := by
    rw [he, evenFactor_eq, ← sqSub_mul, oddPart_sqSub]
  rw [alternating_perturb, oddPart_add, oddPart_C_mul, oddPart_sub, ho, zero_add, sub_zero]

theorem odd_bracket (M : RPoly → RPoly) (f g : RPoly) :
    oddPart (bracket (perturb 1 M) f g) =
      bracket M (evenPart f) (evenPart g) + bracket M (oddPart f) (oddPart g) := by
  rw [bracket, oddPart_sub, oddPart_mul, oddPart_mul]
  simp only [bracket, perturb, C_1, one_mul, evenPart_add,
    oddPart_add, evenPart_sqSub, oddPart_sqSub, evenPart_X_sqSub, oddPart_X_sqSub]
  ring

theorem odd_alternating (M : RPoly → RPoly) (h : Fin ℓ → RPoly) (a F G : RPoly) :
    oddPart (alternating (perturb 1 M) h (a * sqSub F) (a * sqSub G)) =
      alternating M (fun i => evenPart (h i * a)) F G +
        alternating M (fun i => oddPart (h i * a)) F G := by
  rw [alternating, oddPart_sum, alternating, alternating, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← mul_assoc, odd_bracket]
  simp only [evenPart_mul, oddPart_mul, evenPart_sqSub, oddPart_sqSub, mul_zero,
    add_zero, zero_add]

end Two
end CriticalFeedback
