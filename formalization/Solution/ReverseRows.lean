module

public import Solution.WedgeVariation

/-! # Reflection of coefficient stacks and dilated rows in fixed grade -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback
variable {d n : ℕ}

theorem Converges.reflect {ι : Type} {l : Filter ι} {u : ι → RPoly} {p : RPoly}
    (h : Converges l d u p) :
    Converges l d (fun i => Polynomial.reflect d (u i)) (Polynomial.reflect d p) := by
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl h.1),
    h.2.1.mono fun i hi => natDegree_reflect_le.trans (max_le le_rfl hi),fun j => ?_⟩
  simp only [coeff_reflect]
  exact h.coeffs _

namespace Dilation
variable {q : ℝ} {s : Lists} {H : Generators s.n}

theorem validQ.inv (hq : validQ q) : validQ q⁻¹ := by
  refine ⟨inv_lt_zero.mpr hq.1,fun he => hq.2 ?_⟩
  simpa using congrArg Inv.inv he

theorem gradeV.reflect {F : Vec n} (hf : gradeV d F) :
    gradeV d (Polynomial.reflect d ∘ F) := gradeV_nat.mpr fun i =>
  natDegree_reflect_le.trans (max_le le_rfl (gradeV_nat.mp hf i))

theorem paired.reverse (h : paired s.dF s.dG H) :
    paired s.dF s.dG (reverseRows s H) := by
  refine ⟨h.1.reflect,h.2.1.reflect,(frame_split_stack _ _).mpr ?_⟩
  have he {Y : Vec s.n} {d : ℕ} {v : Fin s.n → ℝ}
      (hz : coefficients d (reflect d ∘ Y) *ᵥ v = 0) :
      coefficients d Y *ᵥ v = 0 := by
    funext i
    let j : Fin (d+1) := ⟨d-i.val,by omega⟩
    have e : revAt d j.val = i.val := by
      rw [revAt_le (by dsimp [j];omega)]
      dsimp [j]
      omega
    simpa only [mulVec,dotProduct,coefficients,of_apply,Function.comp_apply,
      coeff_reflect,e,Pi.zero_apply] using congrFun hz j
  exact fun v u w => (frame_split_stack _ _).mp h.2.2 v (he u) (he w)

theorem reflect_dilHom (hq : q ≠ 0) {p : RPoly} (hp : grade d p) :
    reflect d (dilHom q p) = C (q^d) * dilHom q⁻¹ (reflect d p) := by
  ext i
  rw [coeff_reflect,coeff_dilHom,coeff_C_mul,coeff_dilHom,coeff_reflect]
  rcases le_or_gt i d with h|h
  · rw [revAt_le h,← mul_assoc,inv_pow,pow_sub₀ _ hq h]
  rw [revAt_eq_self_of_lt h,coeff_eq_zero_of_natDegree_lt ((grade_nat.mp hp).trans_lt h),
    mul_zero,mul_zero,mul_zero]

theorem reflect_step_row (hq : validQ q) {Y : Vec n} (hy : gradeV d Y) (i : ℕ) (j : Fin n) :
    reflect d (step q Y i j) = C ((q^i)^d) * step q⁻¹ (reflect d ∘ Y) i j := by
  have he := reflect_dilHom (d := d) (pow_ne_zero i hq.ne) (hy j)
  rw [← inv_pow] at he
  exact he

theorem reflect_prefix {p : RPoly} (hp : grade d p) (k : ℕ) :
    reflect (2*k+d) (X^k*p) = X^k * reflect d p := by
  rw [reflect_mul _ _ (by rw [natDegree_X_pow];omega : (X^k : RPoly).natDegree ≤ 2*k)
    (grade_nat.mp hp),reflect_monomial,revAt_le (by omega),show 2*k-k=k by omega]

theorem reflect_graded_rows (A : Form n) (a : Fin n → ℕ)
    (ha : ∀ i j, (A i j).natDegree ≤ a i) :
    reflect (∑ i, a i) A.det = (Matrix.of fun i j => reflect (a i) (A i j)).det := by
  rw [← det_transpose A,← det_transpose (Matrix.of _)]
  exact reflect_graded_det Aᵀ a fun i j => ha j i

theorem reflect_applyV {U Y : Vec n} {h : ℕ} (hu : gradeV h U) (hy : gradeV d Y) :
    reflect (h+d) (applyV U Y) = applyV (reflect h ∘ U) (reflect d ∘ Y) := by
  rw [applyV,reflect_finsetSum]
  exact sum_congr rfl fun i _ =>
    reflect_mul _ _ (gradeV_nat.mp hu i) (gradeV_nat.mp hy i)

theorem reflect_target {U Y : Vec n} {h k j : ℕ} {α : ℝ} {J : RPoly}
    (hq : validQ q) (hu : gradeV h U) (hy : gradeV d Y) (hj : grade j J)
    (he : h+d = 2*k+j) (hm : applyV U (step q Y k) = C α * X^k * J) :
    applyV (reflect h ∘ U) (step q⁻¹ (reflect d ∘ Y) k) =
      C (α / (q^k)^d) * X^k * reflect j J := by
  have hh : gradeV d (step q Y k) := fun i => (hy i).dilHom _
  have ht := reflect_applyV hu hh
  have hp : reflect d ∘ step q Y k = scaleV (C ((q^k)^d)) (step q⁻¹ (reflect d ∘ Y) k) :=
    funext (reflect_step_row hq hy k)
  rw [hp,applyV_scaleV,hm,mul_assoc (C α),he,reflect_C_mul,reflect_prefix hj] at ht
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero d (pow_ne_zero k hq.ne)))
  rw [← ht,← mul_assoc,← mul_assoc,← mul_assoc,← map_mul,mul_div_cancel₀ _ (pow_ne_zero d (pow_ne_zero k hq.ne))]

end Dilation
end CriticalFeedback
