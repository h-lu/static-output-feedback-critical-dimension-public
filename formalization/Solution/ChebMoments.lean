module

public import Solution.SineMoments

/-! # The recurrence coordinates of polynomials of bounded degree -/

public section
noncomputable section
open Polynomial
namespace CriticalFeedback

theorem S_formula (n : ℕ) (y : ℂ) (hy : y ≠ 0) (hp : y ≠ 1) (hm : y ≠ -1) :
    (S n).eval₂ Complex.ofRealHom (y + y⁻¹) =
      (y^(n+1) - (y⁻¹)^(n+1)) / (y - y⁻¹) := by
  have hn : y - y⁻¹ ≠ 0 := sub_ne_zero.mpr fun e =>
    (inv_eq_self₀.mp e.symm).elim hm (fun h => h.elim hy hp)
  rw [eq_div_iff hn]
  induction n using Nat.twoStepInduction with
  | zero => simp [S]
  | one => simp only [S,eval₂_X];ring
  | more n h g =>
    rw [S,eval₂_sub,eval₂_mul,eval₂_X,sub_mul,mul_assoc _ (eval₂ _ _ _),g,h]
    linear_combination (y^(n+1) - (y⁻¹)^(n+1)) * mul_inv_cancel₀ hy

theorem chebyshevMoments : ChebyshevMoments :=
  ⟨fun i => ⟨(S_shape i).1,(S_shape i).2,S_formula i⟩,moment_S_mul,
    fun _ h => moment_square h⟩

theorem subtract_top {f g : RPoly} {k : ℕ} (hf : f.natDegree ≤ k+1)
    (hg : g.natDegree = k+1) (hm : g.Monic) :
    (f - f.coeff (k+1) • g).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub,smul_eq_C_mul,coeff_C_mul]
  rcases (show k+1 ≤ n by omega).eq_or_lt with rfl|h
  · rw [← hg,hm.coeff_natDegree,mul_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (hg.trans_lt h),mul_zero,sub_zero]

theorem linear_test (A : ℕ → RPoly) (ha : ∀ i, (A i).Monic ∧ (A i).natDegree = i)
    (h0 : A 0 = 1) {k : ℕ} {F G : RPoly →ₗ[ℝ] ℝ}
    (h : ∀ j ≤ k, F (A j) = G (A j)) {p : RPoly} (hp : p.natDegree ≤ k) :
    F p = G p := by
  induction k generalizing p with
  | zero =>
    have he : p = p.coeff 0 • A 0 := by
      rw [h0,smul_eq_C_mul,mul_one];exact eq_C_of_natDegree_le_zero hp
    rw [he,map_smul,map_smul,h 0 le_rfl]
  | succ k ih =>
    have he := ih (fun j hj => h j (by omega)) (subtract_top hp (ha (k+1)).2 (ha (k+1)).1)
    rw [map_sub,map_sub,map_smul,map_smul,h _ le_rfl] at he
    exact sub_left_inj.mp he

theorem orthogonal_linear (A : ℕ → RPoly) (ha : ∀ i, (A i).Monic ∧ (A i).natDegree = i)
    (h0 : A 0 = 1) {n : ℕ} {a : ℝ} (L : RPoly →ₗ[ℝ] ℝ)
    (h : ∀ j, L (A n * A j) = if n = j then a else 0)
    {p : RPoly} (hp : p.natDegree ≤ n) : L (A n * p) = a * p.coeff n := by
  apply linear_test A ha h0 (F := L.comp (LinearMap.mulLeft ℝ (A n)))
    (G := a • lcoeff ℝ n) _ hp
  intro j hj
  change L (A n * A j) = a * (A j).coeff n
  rw [h]
  rcases hj.eq_or_lt with rfl|hj
  · have ht := (ha j).1.coeff_natDegree
    rw [(ha j).2] at ht
    rw [ite_eq_left rfl,ht,mul_one]
  rw [ite_eq_right hj.ne',coeff_eq_zero_of_natDegree_lt ((ha _).2.trans_lt hj),mul_zero]

theorem moment_top {n : ℕ} {p : RPoly} (hp : p.natDegree ≤ n) : moment (S n * p) = p.coeff n :=
  (orthogonal_linear S S_shape (by simp [S]) momentMap (moment_S_mul n) hp).trans (one_mul _)

namespace Dilation

theorem sc_pair (n m : ℕ) : sc (P n * P m) = if n = m then sign n else 0 := by
  have he (y : ℝ) : (axis (P n * P m) y).re =
      (Complex.I^n * Complex.I^m).re * (S n * S m).eval y := by
    rw [show axis (P n * P m) y = axis (P n) y * axis (P m) y from eval₂_mul _ _,
      P_axis,P_axis,mul_mul_mul_comm,← Complex.ofReal_mul,← eval_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  simp only [sc,he,mean_mul]
  change _ * moment (S n * S m) = _
  rw [moment_S_mul]
  split_ifs with h
  · subst m
    rw [mul_one,← mul_pow,← sq,Complex.I_sq,sign]
    exact (congrArg Complex.re (show (-1:ℂ)^n = Complex.ofReal ((-1:ℝ)^n) by simp)).trans (Complex.ofReal_re _)
  rw [mul_zero]

theorem sc_top {n : ℕ} {p : RPoly} (hp : p.natDegree ≤ n) :
    sc (P n * p) = sign n * p.coeff n :=
  orthogonal_linear P P_shape (by simp [P]) scMap (sc_pair n) hp

theorem semicircle : Semicircle :=
  ⟨fun j => ⟨(P_shape j).1,P_degree j,P_coprime j,P_axis j,fun _ hp => sc_top hp,
    P_derivative j⟩,fun _ hp => sc_positive hp⟩

end Dilation
end CriticalFeedback
