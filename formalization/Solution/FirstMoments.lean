module

public import Solution.ImaginaryMean

/-! # The first possible moments of the two finite polynomials -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem meet_T_zero {f : RPoly} {k i : ℕ} (hf : f.natDegree < k)
    (hi : k ≤ i) (ho : ¬Even i → k+2 ≤ i) : meet (f*T i) = 0 := by
  by_cases h : Even i
  · have hu := Nat.even_iff.mp h
    have hd : f.natDegree < 2*(i/2) := by omega
    rw [T_even_eq h,meet_hat hd.le,coeff_eq_zero_of_natDegree_lt hd]
  have hu := ho h
  rw [Nat.even_iff] at h
  have hd : f.natDegree < 2*(i/2)-1 := by omega
  rw [show T i = X*hat (i/2) by rw [← T_odd,show 2*(i/2)+1=i by omega],
    meet_X_hat (by omega) hd.le,coeff_eq_zero_of_natDegree_lt hd]

theorem meet_first_zero {x : Core} (ha : 1 ≤ a) (hg : e.ok a) (hx : x.ok e) :
    (∀ f : RPoly, f.natDegree < e.p₀ a → meet (f*x.Y a (-1)) = 0) ∧
    (∀ f : RPoly, f.natDegree < e.p₀ a-2 → meet (f*x.D a (-1)) = 0) := by
  obtain ⟨c,hc,hy,hz⟩ := core_expansion ha hg hx (-1)
  have hi (i : ℕ) (hn : c i ≠ 0) : e.p₀ a ≤ i ∧ (¬Even i → e.p₀ a+2 ≤ i) := by
    have h := (hc i hn).1
    refine ⟨(first_bound e a i).trans h,fun ht => ?_⟩
    unfold firstIndex at h
    rw [ite_eq_right ht,ite_eq_right ht] at h
    split at h <;> omega
  have hY (f : RPoly) (hf : f.natDegree < e.p₀ a) : meet (f*x.Y a (-1)) = 0 := by
    rw [hy,mul_sum,meet_sum]
    apply sum_eq_zero
    intro i _
    by_cases hn : c i = 0
    · rw [hn,map_zero,zero_mul,mul_zero,meet_zero]
    rw [mul_left_comm,meet_scale,meet_T_zero hf (hi i hn).1 (hi i hn).2,mul_zero]
  refine ⟨hY,fun f hf => ?_⟩
  have hd : (f*(C (μ a)*X)).natDegree < e.p₀ a := by
    apply natDegree_mul_le.trans_lt
    have hm := natDegree_C_mul_le (μ a) (X : RPoly)
    rw [natDegree_X] at hm
    omega
  rw [← sub_sub_cancel (C (μ a)*X*x.Y a (-1)) (x.D a (-1)),hz, mul_sub,← mul_assoc,
    meet_sub,hY _ hd,mul_sum,meet_sum,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro i _
  by_cases hn : c i = 0
  · rw [hn,map_zero,zero_mul,mul_zero,meet_zero]
  obtain ⟨hu,ho⟩ := hi i hn
  rw [mul_left_comm,meet_scale,lowerT,ite_eq_right (by omega),
    meet_T_zero hf (by omega) (by simp only [Nat.even_iff] at *;omega),mul_zero]

theorem firstMoments : FirstMoments := by
  intro a e x ha hg hx
  obtain ⟨hy,hd⟩ := meet_first_zero ha hg hx
  exact ⟨fun k hk => hy _ (by rw [natDegree_X_pow];exact hk),
    fun k hk => hd _ (by rw [natDegree_X_pow];exact hk)⟩

end CriticalFeedback.Reflection
