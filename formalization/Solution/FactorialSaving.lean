module

public import Solution.InsertionCosts

/-! # Eliminating the highest coefficient at each differentiation -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n d : ℕ} {Y : Vec n}

@[expose] def dropTop (d : ℕ) (Y : Vec n) :=
  scaleV X (deriv Y 1) - scaleV (C d) Y

theorem dropTop_grade (hy : gradeV (d+1 : ℕ) Y) : gradeV d (dropTop (d+1) Y) := by
  rw [gradeV_nat]
  intro i
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|k) hk
  · omega
  change (X * derivative (Y i) - C ((d+1:ℕ):ℝ) * Y i).coeff (k+1) = 0
  rw [coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
  rcases eq_or_ne k d with h|h
  · subst k
    push_cast
    ring
  · have hdeg := gradeV_nat.mp hy i
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (Y i).natDegree < k+1)]
    ring

theorem dropTop_deriv (d j : ℕ) (Y : Vec n) :
    deriv (dropTop d Y) j = scaleV X (deriv Y (j+1)) - scaleV (C ((d:ℝ)-j)) (deriv Y j) := by
  induction j with
  | zero => simp [dropTop]
  | succ j ih =>
    rw [deriv_succ,ih,deriv_succ Y (j+1)]
    funext i
    change derivative (X * deriv Y (j+1) i - C ((d:ℝ)-j) * deriv Y j i) =
      X * derivative (deriv Y (j+1) i) - C ((d:ℝ)-↑(j+1)) * deriv Y (j+1) i
    rw [derivative_sub,derivative_mul,derivative_X,derivative_C_mul,
      show derivative (deriv Y j i) = deriv Y (j+1) i by rw [deriv_succ];rfl]
    simp only [Nat.cast_add,Nat.cast_one,map_sub,map_add,map_one]
    ring

theorem deriv_above (hy : gradeV d Y) {j : ℕ} (hj : d < j) : deriv Y j = 0 := by
  funext i
  exact iterate_derivative_eq_zero (lt_of_le_of_lt (gradeV_nat.mp hy i) hj)

theorem factorialSaving : FactorialSaving := by
  intro n h d j T Y ht hy hk
  induction j generalizing d Y with
  | zero =>
    rw [deriv_zero]
    simpa using ht.apply hy
  | succ j ih =>
    cases d with
    | zero =>
      rw [deriv_above hy (by omega : 0 < j+1)]
      exact Or.inl (by simp [applyV])
    | succ d =>
      have he := ih _ _ (dropTop_grade hy) (by
        intro i hi
        rw [dropTop_deriv,applyV_sub,applyV_scaleV,applyV_scaleV,
          hk _ (by omega),hk _ (by omega),mul_zero,mul_zero,sub_zero])
      rw [dropTop_deriv,applyV_sub,applyV_scaleV,applyV_scaleV,hk j (by omega),mul_zero,sub_zero,
        ← pow_one (X : RPoly)] at he
      exact he.strip.mono (by omega)

theorem grade.eval_zero {m : ℕ} {f : RPoly} (hf : grade ((m:ℤ)-1) f)
    {w : Fin m → ℝ} (hw : Function.Injective w) (he : ∀ i, f.eval (w i) = 0) : f = 0 := by
  rcases hf with h|h
  · exact h
  exact f.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hw he (by rw [Fintype.card_fin];omega)

theorem weightedSquare : WeightedSquare := by
  intro l w a f g hw ha hf hg he
  have hn (i : Fin l) : 0 ≤ (f.eval (w i))^2 - w i * (g.eval (w i))^2 :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (ha i).1.le (sq_nonneg _)).trans (sq_nonneg _))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (ha i).2.le (hn i))).mp he
  have h (i : Fin l) : f.eval (w i) = 0 ∧ g.eval (w i) = 0 := by
    have hi := (mul_eq_zero.mp (hz i (mem_univ _))).resolve_left (ha i).2.ne'
    have hf' : f.eval (w i) = 0 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (ha i).1.le (sq_nonneg (g.eval (w i)))]
    rw [hf',zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at hi
    exact ⟨hf',sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (ha i).1.ne)⟩
  exact ⟨hf.eval_zero hw (fun i => (h i).1),hg.eval_zero hw (fun i => (h i).2)⟩

end CriticalFeedback.Dilation
