module

public import Solution.OddNormalize
public import Solution.EvenDeterminant

/-! # The two successive leading coefficients of the odd row determinant -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

@[expose] def oddA (m F Z : ℝ) : RPoly := oddF m F Z + (X^2+3)
@[expose] def oddP (m F Z : ℝ) := C m*X*oddA m F Z - 1
@[expose] def oddQ (m F Z : ℝ) := C m*X*(-1) - oddF m F Z

@[expose] def oddDet (m F Z b : ℝ) (h : RPoly) :=
  reflectionDet (C b*oddA m F Z+h*oddP m F Z) (C b*(-1)+h*oddQ m F Z)

theorem odd_degrees (m F Z : ℝ) :
    (oddA m F Z).natDegree ≤ 2 ∧ (oddP m F Z).natDegree ≤ 3 ∧ (oddQ m F Z).natDegree ≤ 1 := by
  have hf : (oddF m F Z).natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have ht : (oddA m F Z).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (by rw [← C_ofNat 3,natDegree_X_pow_add_C]))
  have hm := natDegree_C_mul_le m (X : RPoly)
  rw [natDegree_X] at hm
  refine ⟨ht,(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by simp)),
    (natDegree_sub_le _ _).trans (max_le ?_ hf)⟩
  simp only [mul_neg_one,natDegree_neg,hm]

theorem FiniteData.ok.odd_det (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : l.δ a e = 3) {j : ℕ} (hj : 1 ≤ j) {c F Z : ℝ}
    (hy : C c*l.Y a = oddY j (μ a) F Z) (hz : C c*l.Z a = oddZ j (μ a) F Z) :
    oddDet (μ a) F Z l.β' l.η = 0 := by
  obtain ⟨hu,_,hk⟩ := hl.high ha hg (by omega)
  obtain ⟨ht,hp,hq⟩ := odd_degrees (μ a) F Z
  apply FiniteData.det_zero hj hl (w := C c*l.core.w)
  · rw [mul_left_comm,hl.row,mul_sub,mul_left_comm _ _ (l.Y a),hy,mul_left_comm _ _ (l.Z a),
      hz,oddY,oddZ,hat_next hj,entry,oddP,oddQ,oddA]
    ring
  have h1 := scaled_degree l.β' _ l.η _ (ht.trans (by decide)) hp (le_refl _)
  have h2 := scaled_degree l.β' (-1) l.η _ (by simp) hq (le_refl _)
  omega

theorem odd_pure (m F Z : ℝ) :
    reflectionDet (oddP m F Z) (oddQ m F Z) =
    C (-2*m*(F-m^2*Z*(Z-1)))*X^3 + C (-2*m*oddK F Z)*X := by
  simp only [oddP,oddQ,oddA,oddF,oddK,reflectionDet,negArg_mul,negArg_sub,negArg_add,negArg_neg,
    negArg_C,negArg_X,negArg_pow,negArg_one,negArg_three,map_mul,map_add,map_sub,map_pow,
    map_one,map_neg,map_ofNat]
  ring

theorem oddK_pos {m F Z : ℝ} (hm : 3 ≤ m) (hz : 5/2 < Z) (hf : F = m^2*Z*(Z-1)) :
    0 < oddK F Z := by
  have ht : 9 ≤ m^2 := by nlinarith
  have hp : Z < F := by
    rw [hf]
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ Z*(Z-1) by nlinarith)]
  unfold oddK
  nlinarith

theorem odd_forced {m F Z b : ℝ} {h : RPoly} (hm : 3 ≤ m) (hz : 5/2 < Z)
    (hn : h ≠ 0) (hk : 2 ≤ h.natDegree) (hd : oddDet m F Z b h = 0) :
    F = m^2*Z*(Z-1) ∧ 0 < oddK F Z ∧ h.natDegree = 2 := by
  obtain ⟨ht,hp,hq⟩ := odd_degrees m F Z
  have hi : reflectionDet (oddP m F Z) (oddQ m F Z) ≠ 0 →
      h.natDegree + (reflectionDet (oddP m F Z) (oddQ m F Z)).natDegree ≤ 3 :=
    mix_degree hn hd (by simp;omega) (by omega) (by simp;omega)
  have hu : (reflectionDet (oddP m F Z) (oddQ m F Z)).natDegree ≤ 1 := by
    by_cases hc : reflectionDet (oddP m F Z) (oddQ m F Z) = 0
    · rw [hc,natDegree_zero];decide
    have := hi hc
    omega
  have hc := coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by decide : 1 < 3))
  rw [odd_pure] at hc
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X,ite_eq_left rfl,
    ite_eq_right (by decide),mul_zero,add_zero,mul_one] at hc
  have hf : F = m^2*Z*(Z-1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by linarith))
  have hpos := oddK_pos hm hz hf
  have hb : reflectionDet (oddP m F Z) (oddQ m F Z) ≠ 0 := by
    rw [odd_pure,sub_eq_zero.mpr hf,mul_zero,map_zero,zero_mul,zero_add]
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (by nlinarith) hpos.ne')) X_ne_zero
  have hi' := hi hb
  have ho := Nat.odd_iff.mp (reflected_odd hb)
  exact ⟨hf,hpos,by omega⟩

end CriticalFeedback.Reflection
