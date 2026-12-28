module

public import Solution.ShortExpansion

/-! # Rows on two consecutive shifted polynomials for both parities -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

@[expose] def FiniteData.entry (l : FiniteData) (a : ℕ) := C l.β' + C (μ a)*X*l.η

theorem FiniteData.ok.row (hl : l.ok a e) :
    l.G*l.core.w = l.entry a*l.Y a - l.η*l.Z a := by
  rw [hl.2.2.2,l.D_eq,entry];ring

theorem FiniteData.ok.entry_det (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) :
    reflectionDet (l.entry a) (-l.η) ≠ 0 ∧
    (reflectionDet (l.entry a) (-l.η)).natDegree = 2*l.η.natDegree+1 := by
  have hn := (degreeErrors _ _ _ ha hg hl).2.2.1
  have hn' := mt negArg_eq_zero.mp hn
  have hi : reflectionDet (l.entry a) (-l.η) =
      C l.β' * (l.η-negArg l.η) - C (2*μ a)*(X*(l.η*negArg l.η)) := by
    simp only [reflectionDet,entry,negArg_neg,negArg_add,negArg_C,negArg_X,negArg_mul,
      map_mul,map_ofNat]
    ring
  have hd : (C (2*μ a)*(X*(l.η*negArg l.η))).natDegree = 2*l.η.natDegree+1 := by
    rw [natDegree_C_mul (mul_pos (by norm_num) (mu_pos a)).ne',natDegree_X_mul (mul_ne_zero hn hn'),
      natDegree_mul hn hn',negArg_degree,two_mul]
  have ht := (natDegree_C_mul_le l.β' (l.η-negArg l.η)).trans
    (natDegree_sub_le_of_le (le_refl _) (negArg_degree _).le)
  rw [max_self] at ht
  have he := natDegree_sub_eq_right_of_natDegree_lt (ht.trans_lt (show l.η.natDegree <
    (C (2*μ a)*(X*(l.η*negArg l.η))).natDegree by omega))
  rw [hi]
  refine ⟨?_,he.trans hd⟩
  intro hz
  rw [hz,natDegree_zero] at he
  omega

theorem FiniteData.ok.single (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    {j : ℕ} {f : RPoly} (hj : 1 ≤ j) (hy : l.Y a = f*hat j) (hz : l.Z a = f*hat (j-1)) :
    l.u.natDegree ≤ f.natDegree+l.η.natDegree := by
  have hf := left_ne_zero_of_mul (hy ▸ hl.Y_ne ha hg : f*hat j ≠ 0)
  have hf' := mt negArg_eq_zero.mp hf
  have he : l.G*l.core.w = (f*l.entry a)*hat j + (f*(-l.η))*hat (j-1) := by
    rw [hl.row,hy,hz];ring
  have ht : l.G ∣ f * negArg f * reflectionDet (l.entry a) (-l.η) := by
    rw [show f * negArg f * reflectionDet (l.entry a) (-l.η) =
        reflectionDet (f*l.entry a) (f*(-l.η)) by
      simp only [reflectionDet,negArg_mul];ring]
    exact reflectedDivisibility j _ _ _ _ hj he
  obtain ⟨hn,hd⟩ := hl.entry_det ha hg
  have h := natDegree_le_of_dvd ht (mul_ne_zero (mul_ne_zero hf hf') hn)
  rw [hl.G_degree,natDegree_mul (mul_ne_zero hf hf') hn,natDegree_mul hf hf',negArg_degree,hd] at h
  omega

theorem FiniteData.ok.even_pair (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Even e.ℓ) {j : ℕ} (hj : 2*j = e.p₀ a) :
    ∃ f q₀ q₁ : ℝ, l.Y a = C f*hat j + affine q₀ q₁*hat (j+1) ∧
      l.Z a = C f*hat (j-1) + affine q₀ q₁*hat j ∧
      (l.δ a e < 2 → q₀ = 0) ∧ (l.δ a e < 3 → q₁ = 0) ∧
      (l.δ a e = 3 → q₁ = (l.Y a).leadingCoeff) := by
  obtain ⟨c,hc,hk,hy,hz⟩ := hl.short ha hg (j := j) (by rw [ite_eq_left he,hj])
  have hu : c (2*j+1) = 0 := by
    by_contra h
    have hc' := (hc _ h).1
    rw [firstIndex,ite_eq_left he,ite_eq_right (by rw [Nat.even_iff];omega)] at hc'
    omega
  have hd := hl.dY ha hg
  refine ⟨c (2*j),c (2*j+2),c (2*j+3),?_,?_,?_,?_,?_⟩
  · simpa only [hu,affine,map_zero,zero_mul,add_zero] using hy
  · simpa only [hu,affine,map_zero,zero_mul,add_zero] using hz
  · intro ht;by_contra h;have := (hc _ h).2;omega
  · intro ht;by_contra h;have := (hc _ h).2;omega
  intro ht
  rw [show 2*j+3=(l.Y a).natDegree by omega,hk]

theorem FiniteData.ok.odd_pair (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Odd e.ℓ) {j : ℕ} (hj : 2*j = e.p₀ a+1) :
    ∃ f₀ f₁ q : ℝ, l.Y a = affine f₀ f₁*hat j + C q*hat (j+1) ∧
      l.Z a = affine f₀ f₁*hat (j-1) + C q*hat j ∧
      (l.δ a e < 3 → q = 0) ∧ (l.δ a e = 3 → q = (l.Y a).leadingCoeff) := by
  obtain ⟨c,hc,hk,hy,hz⟩ := hl.short ha hg (j := j)
    (by rw [ite_eq_right (Nat.not_even_iff_odd.mpr he),hj])
  have hd := hl.dY ha hg
  have ht := (degreeErrors _ _ _ ha hg hl).2.2.2.2
  have hu : c (2*j+3) = 0 := by by_contra h;have := (hc _ h).2;omega
  refine ⟨c (2*j),c (2*j+1),c (2*j+2),?_,?_,?_,?_⟩
  · simpa only [hu,affine,map_zero,zero_mul,add_zero] using hy
  · simpa only [hu,affine,map_zero,zero_mul,add_zero] using hz
  · intro hh;by_contra h;have := (hc _ h).2;omega
  intro hh
  rw [show 2*j+2=(l.Y a).natDegree by omega,hk]

end CriticalFeedback.Reflection
