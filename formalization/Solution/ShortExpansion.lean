module

public import Solution.ReflectedDivisibility

/-! # The four possible consecutive basis indices after the degree test -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

@[expose] def FiniteData.Z (l : FiniteData) (a : ℕ) := C (μ a)*X*l.Y a - l.D a

theorem FiniteData.D_eq (l : FiniteData) (a : ℕ) : l.D a = C (μ a)*X*l.Y a - l.Z a :=
  (sub_sub_cancel ..).symm

theorem FiniteData.ok.Y_ne (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) : l.Y a ≠ 0 :=
  (hl.1.DY_ne ha hg (by norm_num : (-1 : ℝ) ≠ 0)).2

theorem FiniteData.ok.dY (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) :
    (l.Y a).natDegree = e.p₀ a + l.δ a e := by
  have hb : e.p₀ a ≤ (l.Y a).natDegree := (hl.1.degrees ha hg (by norm_num : (-1:ℝ) ≠ 0)).1
  unfold δ;omega

theorem FiniteData.ok.dZ (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) :
    (l.Z a).natDegree ≤ (l.Y a).natDegree-2 :=
  ((core_expansion ha hg hl.1 (-1)).top (hl.Y_ne ha hg)).2.2.1

theorem FiniteData.ok.dD (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) :
    (l.D a).natDegree = (l.Y a).natDegree+1 :=
  (hl.1.degrees ha hg (by norm_num : (-1 : ℝ) ≠ 0)).2.2

theorem Grades.ok.p_even (hg : e.ok a) (ha : 1 ≤ a) (he : Even e.ℓ) :
    2*(e.p₀ a/2) = e.p₀ a := by
  have h := hg.basis_bounds ha
  rw [Nat.even_iff] at he
  omega

theorem Grades.ok.p_odd (hg : e.ok a) (ha : 1 ≤ a) (he : Odd e.ℓ) :
    2*((e.p₀ a+1)/2) = e.p₀ a+1 := by
  have h := hg.basis_bounds ha
  rw [Nat.odd_iff] at he
  omega

theorem short_sum {c : ℕ → ℝ} {m b : ℕ} (f : ℕ → RPoly)
    (hc : ∀ i, c i ≠ 0 → b ≤ i ∧ i < b+4 ∧ i < m) :
    ∑ i ∈ range m, C (c i)*f i =
      C (c b)*f b + C (c (b+1))*f (b+1) +
      C (c (b+2))*f (b+2) + C (c (b+3))*f (b+3) := by
  trans ∑ i ∈ Ico b (b+4), C (c i)*f i
  · apply sum_congr_of_eq_on_inter _ _ (fun _ _ _ => rfl)
    · intro i _ hi
      rw [show c i = 0 from by_contra fun h =>
        hi (mem_Ico.mpr ⟨(hc i h).1,(hc i h).2.1⟩),map_zero,zero_mul]
    intro i _ hi
    rw [show c i = 0 from by_contra fun h => hi (mem_range.mpr (hc i h).2.2),map_zero,zero_mul]
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp [sum_range_succ]

@[expose] def affine (x y : ℝ) : RPoly := C x + C y * X

theorem FiniteData.ok.short (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) {j : ℕ}
    (hj : 2*j = (if Even e.ℓ then e.p₀ a else e.p₀ a+1)) :
    ∃ c : ℕ → ℝ, (∀ i, c i ≠ 0 → firstIndex a e i ≤ i ∧ i ≤ (l.Y a).natDegree) ∧
      c (l.Y a).natDegree = (l.Y a).leadingCoeff ∧
      l.Y a = affine (c (2*j)) (c (2*j+1))*hat j +
        affine (c (2*j+2)) (c (2*j+3))*hat (j+1) ∧
      l.Z a = affine (c (2*j)) (c (2*j+1))*hat (j-1) +
        affine (c (2*j+2)) (c (2*j+3))*hat j := by
  obtain ⟨_,ht,_,c,hc,hk,hy,hz⟩ := (core_expansion ha hg hl.1 (-1)).top (hl.Y_ne ha hg)
  change (l.Y a).natDegree < e.M a at ht
  change ∀ i, c i ≠ 0 → firstIndex a e i ≤ i ∧ i ≤ (l.Y a).natDegree at hc
  have he := (degreeErrors a e l ha hg hl).2.2.2.2
  have hb := (hg.basis_bounds ha).1
  have hj' : 1 ≤ j := by split at hj <;> omega
  have hs (i : ℕ) (hi : c i ≠ 0) : 2*j ≤ i ∧ i < 2*j+4 ∧ i < e.M a := by
    obtain ⟨hi',ht'⟩ := hc i hi
    have hd := hl.dY ha hg
    unfold firstIndex at hi'
    split_ifs at hj hi' <;> omega
  refine ⟨c,hc,hk,?_,?_⟩
  · rw [Y,hy,short_sum _ hs,show 2*j+3=2*(j+1)+1 by omega,show 2*j+2=2*(j+1) by omega,
      T_even,T_odd,T_even,T_odd,affine,affine]
    ring
  change l.Z a = _ at hz
  rw [hz,short_sum _ hs,lowerT,lowerT,lowerT,lowerT]
  simp only [ite_eq_right (show ¬2*j < 2 by omega),ite_eq_right (show ¬2*j+1 < 2 by omega),
    ite_eq_right (show ¬2*j+2 < 2 by omega),ite_eq_right (show ¬2*j+3 < 2 by omega),
    show 2*j-2=2*(j-1) by omega,show 2*j+1-2=2*(j-1)+1 by omega,
    show 2*j+2-2=2*j by omega,show 2*j+3-2=2*j+1 by omega,T_even,T_odd,affine]
  ring

end CriticalFeedback.Reflection
