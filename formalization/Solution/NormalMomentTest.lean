module

public import Solution.Undeformed
public import Solution.TwoDerivative

/-! # Testing the limiting normal against successive row derivatives -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {I J D : Row}

theorem derivative_vanish {P : Polynomial RPoly}
    (h : ∀ j, ((⇑derivative)^[j] P).eval X = 0) : P = 0 := by
  suffices ∀ k, P.natDegree ≤ k → P = 0 from this P.natDegree le_rfl
  intro k
  induction k generalizing P with
  | zero =>
    intro hk
    have he : P.eval X = 0 := h 0
    rw [eq_C_of_natDegree_le_zero hk,eval_C] at he
    rw [eq_C_of_natDegree_le_zero hk,he,map_zero]
  | succ k ih =>
    intro hk
    have hd : derivative P = 0 := ih (P := derivative P) (fun j => h (j+1))
      ((natDegree_derivative_le P).trans (by omega))
    have he : P.eval X = 0 := h 0
    rw [eq_C_of_derivative_eq_zero hd,eval_C] at he
    rw [eq_C_of_derivative_eq_zero hd,he,map_zero]

theorem kill_coeff (h : ∀ i, dot I (deriv D i) = 0) (j : ℕ) :
    dot I (fun k => C ((D k).coeff j)) = 0 := by
  have he : Centered.phi2 I D = 0 := by
    apply derivative_vanish
    intro i
    rw [Centered.derivative_phi,Centered.phi_eval]
    simpa only [comp_X] using (show applyV I (deriv D i) = 0 from h i)
  change applyV I (constV (vCoeff D j)) = 0
  rw [← Centered.phi_coeff,he,coeff_zero]

theorem shifted_square {f g : RPoly} (h : shiftedMoment (f^2-X*g^2) = 0) :
    f = 0 ∧ g = 0 := by
  let H := (f^2-X*g^2).comp (X-3)
  have he (x : ℝ) : H.eval x = f.eval (x-3)^2 + (3-x)*g.eval (x-3)^2 := by
    simp [H,eval_comp];ring
  have ht (x : ℝ) (hx : inside x) : 0 < 3-x := by linarith [hx.2]
  have hn (x : ℝ) (hx : inside x) : 0 ≤ H.eval x := by
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (ht x hx).le (sq_nonneg _))
  have hz (x : ℝ) (hx : inside x) : f.eval (x-3) = 0 ∧ g.eval (x-3) = 0 := by
    have hz : H.eval x = 0 := (hn x hx).eq_or_lt.elim Eq.symm fun hp =>
      False.elim ((mean_strict H.continuous hn ⟨x,hx,hp⟩).ne' h)
    rw [he] at hz
    obtain ⟨hf,hg⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg (ht x hx).le (sq_nonneg _))).mp hz
    exact ⟨sq_eq_zero_iff.mp hf,sq_eq_zero_iff.mp ((mul_eq_zero.mp hg).resolve_left (ht x hx).ne')⟩
  have zero (p : RPoly) (hp : ∀ x, inside x → p.eval (x-3) = 0) : p = 0 := by
    by_contra hp'
    have ht' : ∀ᶠ x in 𝓝[≠] (-3:ℝ), x ∈ Set.Ioo (-5:ℝ) (-1) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨x,⟨h₁,h₂⟩,hne⟩ := (ht'.and (eventually_eval_ne hp' _)).exists
    exact hne (by simpa only [add_sub_cancel_right] using hp (x+3) ⟨by linarith,by linarith⟩)
  exact ⟨zero f (fun x hx => (hz x hx).1),zero g (fun x hx => (hz x hx).2)⟩

theorem normal_square (hi : dot I D = 0) (hj : dot J D = 0) :
    dot (normalMoment I J) (cross D (rowDeriv D)) =
      (dot I (rowDeriv D))^2 - X*(dot J (rowDeriv D))^2 := by
  have he (U : Row) (hu : dot U D = 0) :
      dot (cross U (rowDeriv U)) (cross D (rowDeriv D)) = (dot U (rowDeriv D))^2 := by
    have ht := test_self U D hu
    rw [test_wedge] at ht
    rw [cross_pair]
    exact ht
  rw [← he I hi,← he J hj]
  simp only [dot,normalMoment,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem normal_step (ha : 1 ≤ a) (hd : rowBound a D) (hi : dot I D = 0) (hj : dot J D = 0)
    (ho : ∀ k, shiftedOrthogonal (2*a-2) (normalMoment I J k)) :
    dot I (rowDeriv D) = 0 ∧ dot J (rowDeriv D) = 0 := by
  have hb : rowBound (2*a-2) (cross D (rowDeriv D)) := by
    intro k
    fin_cases k <;> simp [cross,rowDeriv] <;> exact wronskian_bound (hd _) (hd _) ha
  apply shifted_square
  rw [← normal_square hi hj,shiftedMoment,dot,Polynomial.sum_comp]
  change momentMap _ = 0
  rw [map_sum]
  exact sum_eq_zero fun j _ => ho j _ (hb j)

theorem normalMomentTest : NormalMomentTest := by
  intro a I J D ha hd hi hj ho
  have ht (k : ℕ) : rowBound a (deriv D k) ∧ dot I (deriv D k) = 0 ∧ dot J (deriv D k) = 0 := by
    induction k with
    | zero => rw [deriv_zero];exact ⟨hd,hi,hj⟩
    | succ k ih =>
      rw [deriv_succ]
      exact ⟨fun j => (natDegree_derivative_le (deriv D k j)).trans
        (by have := ih.1 j;omega),normal_step ha ih.1 ih.2.1 ih.2.2 ho⟩
  exact ⟨normal_square hi hj,fun i => ⟨kill_coeff (fun k => (ht k).2.1) i,
    kill_coeff (fun k => (ht k).2.2) i⟩⟩

end CriticalFeedback.Reflection
