module

public import Solution.HighProjection

/-! # The even case in the basis starting at the larger index -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem hat_next {j : ℕ} (hj : 1 ≤ j) :
    hat (j+1) = (X^2+3)*hat j - hat (j-1) := by
  obtain _|j := j
  · omega
  exact hat_recur j

@[simp] theorem negArg_pow (p : RPoly) (n : ℕ) : negArg (p^n) = (negArg p)^n := pow_comp ..
@[simp] theorem negArg_three : negArg 3 = 3 := by simp [negArg]
@[simp] theorem negArg_one : negArg 1 = 1 := one_comp

@[expose] def evenP (m f : ℝ) (q : RPoly) := C m*X*q+C f
@[expose] def evenQ (m f : ℝ) (q : RPoly) := C m*X*C f-q-(X^2+3)*C f

theorem even_degrees (m f : ℝ) {q : RPoly} (hq : q.natDegree ≤ 1) :
    (evenP m f q).natDegree ≤ 2 ∧ (evenQ m f q).natDegree ≤ 2 := by
  have h : (C m*X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  have hs : (X^2+3 : RPoly).natDegree = 2 := by rw [← C_ofNat 3,natDegree_X_pow_add_C]
  constructor
  · exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by simp))
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by rw [natDegree_C];omega)) (by omega)))
    (natDegree_mul_le.trans (by rw [natDegree_C,hs])))

theorem FiniteData.ok.even_det (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) {j : ℕ} (hj : 1 ≤ j) {f : ℝ} {q : RPoly} (hq : q.natDegree ≤ 1)
    (hy : l.Y a = C f*hat j + q*hat (j+1))
    (hz : l.Z a = C f*hat (j-1) + q*hat j) :
    reflectionDet (C l.β'*q + l.η*evenP (μ a) f q)
      (C l.β'*C f + l.η*evenQ (μ a) f q) = 0 := by
  obtain ⟨hu,_,hk⟩ := hl.high ha hg hd
  obtain ⟨hp,hr⟩ := even_degrees (μ a) f hq
  apply FiniteData.det_zero (j := j+1) (by omega) hl (w := l.core.w)
  · rw [hl.row,hy,hz,hat_next hj,Nat.add_sub_cancel,entry,evenP,evenQ]
    ring
  have h1 := scaled_degree l.β' q l.η _ (hq.trans (by decide)) hp (le_refl _)
  have h2 := scaled_degree l.β' (C f) l.η _ (by simp) hr (le_refl _)
  omega

theorem FiniteData.ok.even_linear (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) {j : ℕ} (hj : 1 ≤ j) {f q₀ q₁ : ℝ}
    (hy : l.Y a = C f*hat j + affine q₀ q₁*hat (j+1))
    (hz : l.Z a = C f*hat (j-1) + affine q₀ q₁*hat j) : q₁ ≠ 0 := by
  intro h
  simp only [h,affine,map_zero,zero_mul,add_zero] at hy hz
  have ht := hl.even_det ha hg hd hj (by simp) hy hz
  have he : (C f^2+(X^2+3)*C f*C q₀+C q₀^2)*reflectionDet (l.entry a) (-l.η) = 0 := by
    convert ht using 1
    simp only [entry,reflectionDet,evenP,evenQ,negArg_add,negArg_sub,negArg_neg,
      negArg_mul,negArg_C,negArg_X,negArg_pow,negArg_three]
    ring
  have hk := (mul_eq_zero.mp he).resolve_right (hl.entry_det ha hg).1
  have h₀ := congrArg (fun p : RPoly => p.eval 0) hk
  have h₁ := congrArg (fun p : RPoly => p.eval 1) hk
  norm_num [eval_add,eval_mul,eval_pow] at h₀ h₁
  have hf : f = 0 := by nlinarith [sq_nonneg f,sq_nonneg q₀]
  have hq : q₀ = 0 := by nlinarith [sq_nonneg f,sq_nonneg q₀]
  exact hl.Y_ne ha hg (by rw [hy,hf,hq];simp)

theorem FiniteData.ok.even_pure (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Even e.ℓ) (hd : l.δ a e = 3) {j : ℕ} (hj : 1 ≤ j) {f : ℝ} {q : RPoly}
    (hq : q.natDegree ≤ 1) (hy : l.Y a = C f*hat j + q*hat (j+1))
    (hz : l.Z a = C f*hat (j-1) + q*hat j) :
    reflectionDet (evenP (μ a) f q) (evenQ (μ a) f q) = 0 := by
  have hh : 2 ≤ l.δ a e := by omega
  have ht := hl.even_det ha hg hh hj hq hy hz
  have hg' := (hg.basis_bounds ha).2.2.1
  have hk := (hl.high ha hg hh).2.2
  have hm : (l.Y a).natDegree < e.M a := (hl.1.degrees ha hg (by norm_num : (-1 : ℝ) ≠ 0)).2.1
  have hu := hl.dY ha hg
  unfold Grades.gap at hg'
  unfold Grades.R at hk
  rw [Nat.even_iff] at he
  obtain ⟨hp,hr⟩ := even_degrees (μ a) f hq
  by_contra hn
  have hc := mix_degree (degreeErrors _ _ _ ha hg hl).2.2.1 ht
    (by rw [natDegree_C];omega) (by omega) (by rw [natDegree_C];omega) hn
  omega

end CriticalFeedback.Reflection
