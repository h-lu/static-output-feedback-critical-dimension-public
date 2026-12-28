module

public import Solution.BasisExpansion

/-! # The maximal nonzero coefficient of the simultaneous expansion -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {Y Z : RPoly}

theorem TExpansion.top (h : TExpansion a e Y Z) (hn : Y ≠ 0) :
    e.p₀ a ≤ Y.natDegree ∧ Y.natDegree < e.M a ∧ Z.natDegree ≤ Y.natDegree-2 ∧
    ∃ c : ℕ → ℝ, (∀ i, c i ≠ 0 → firstIndex a e i ≤ i ∧ i ≤ Y.natDegree) ∧
      c Y.natDegree = Y.leadingCoeff ∧
      Y = ∑ i ∈ range (e.M a), C (c i)*T i ∧ Z = ∑ i ∈ range (e.M a), C (c i)*lowerT i := by
  obtain ⟨c,hc,hy,hz⟩ := h
  let I := (range (e.M a)).filter (fun i => c i ≠ 0)
  have hI : I.Nonempty := by
    by_contra hm
    apply hn
    rw [hy]
    apply sum_eq_zero
    intro i hi
    have he : c i = 0 := by_contra fun h => hm ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    rw [he,map_zero,zero_mul]
  let j := I.max' hI
  obtain ⟨hm,hj⟩ := mem_filter.mp (I.max'_mem hI)
  have hp := (first_bound e a j).trans (hc j hj).1
  have hl (i) (hi : c i ≠ 0) : i ≤ j :=
    le_max' I i (mem_filter.mpr ⟨mem_range.mpr (hc i hi).2,hi⟩)
  have htop : Y.coeff j = c j := by
    rw [hy,finsetSum_coeff,sum_eq_single_of_mem j hm,coeff_C_mul,T_top,mul_one]
    intro i _ he
    rw [coeff_C_mul]
    by_cases ht : c i = 0
    · rw [ht,zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt ((T_degree i).trans_lt
      (lt_of_le_of_ne (hl i ht) he)),mul_zero]
  have hd : Y.natDegree = j := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (htop.trans_ne hj)
    rw [hy]
    apply natDegree_sum_le_of_forall_le
    intro i _
    by_cases ht : c i = 0
    · simp [ht]
    exact (natDegree_C_mul_le _ _).trans ((T_degree i).le.trans (hl i ht))
  have hd' : Z.natDegree ≤ j-2 := by
    rw [hz]
    apply natDegree_sum_le_of_forall_le
    intro i _
    by_cases ht : c i = 0
    · simp [ht]
    exact (natDegree_C_mul_le _ _).trans ((lower_degree i).trans (Nat.sub_le_sub_right (hl i ht) _))
  rw [hd]
  exact ⟨hp,mem_range.mp hm,hd',c,fun i hi => ⟨(hc i hi).1,hl i hi⟩,
    by rw [← htop,← hd,coeff_natDegree],hy,hz⟩

theorem core_expansion (ha : 1 ≤ a) (hg : e.ok a) {x : Core} (hx : x.ok e) (lam : ℝ) :
    TExpansion a e (x.Y a lam) (C (μ a)*X*x.Y a lam - x.D a lam) := by
  obtain ⟨_,hp,_,hm⟩ := hg.basis_bounds ha
  have hL := (sizes ha).2.2.2.2.2.1
  have h := TExpansion.polynomial (i := 2*(L a-1)) ha hg (even_two_mul _)
    (by omega) (by omega) ((dil_degree lam _).trans hx.1)
  have k := TExpansion.polynomial (i := 2*L a) ha hg (even_two_mul _)
    (by omega) (by omega) ((dil_degree lam _).trans hx.2.1)
  rw [lowerT,ite_eq_right (by omega),show 2*(L a-1)-2=2*(L a-2) by omega,T_even,T_even] at h
  rw [lowerT,ite_eq_right (by omega),show 2*L a-2=2*(L a-1) by omega,T_even,T_even] at k
  convert h.sub k using 1
  · unfold Core.Y Ypoly Q E;ring
  unfold Core.D Dpoly Core.Y Ypoly A B E Q
  ring

end CriticalFeedback.Reflection
