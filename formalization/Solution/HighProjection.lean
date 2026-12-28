module

public import Solution.MixedDeterminant
public import Solution.EvenBound

/-! # The scalar projection and top term of the finite equation -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

@[expose] def FiniteData.test (l : FiniteData) := l.η*negArg l.core.w

theorem Grades.R_odd (e : Grades) : Odd e.R := by
  rw [Nat.odd_iff,R];omega

theorem FiniteData.ok.test_ne (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) : l.test ≠ 0 :=
  mul_ne_zero (degreeErrors _ _ _ ha hg hl).2.2.1 (mt negArg_eq_zero.mp hl.w_ne)

theorem FiniteData.ok.test_degree (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) : l.test.natDegree + l.δ a e = e.p₀ a+1 := by
  obtain ⟨_,hw,hk⟩ := hl.high ha hg hd
  rw [test,natDegree_mul (degreeErrors _ _ _ ha hg hl).2.2.1 (mt negArg_eq_zero.mp hl.w_ne),
    negArg_degree,hw]
  have := hg.pR ha
  omega

theorem FiniteData.ok.test_leading (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) :
    l.test.leadingCoeff = l.η.leadingCoeff*(l.core.w.leadingCoeff*(-1)^e.j) := by
  rw [test,leadingCoeff_mul,negArg_leading,(hl.high ha hg hd).2.1]

theorem FiniteData.ok.projection (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : l.δ a e = 3) :
    meetSq (l.u*l.core.w) = -meet (l.test*l.Z a) := by
  have ht := hl.test_degree ha hg (by omega)
  have hz : meet ((l.test*(C (μ a)*X))*l.Y a) = 0 := by
    apply (meet_first_zero ha hg hl.1).1
    have h := natDegree_C_mul_le (μ a) (X : RPoly)
    rw [natDegree_X] at h
    exact natDegree_mul_le.trans_lt (by omega)
  rw [hl.scalar ha hg,l.D_eq,← test,mul_sub,meet_sub,← mul_assoc,hz,zero_sub]

theorem FiniteData.ok.top_equation (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) :
    -l.u.leadingCoeff^2 * l.core.w.leadingCoeff =
      μ a * (l.Y a).leadingCoeff * l.η.leadingCoeff := by
  have h₁ : (l.Z a).natDegree < (C (μ a)*X*l.Y a).natDegree := by
    rw [mul_assoc,natDegree_C_mul (mu_pos _).ne',natDegree_X_mul (hl.Y_ne ha hg)]
    exact (hl.dZ ha hg).trans_lt (by omega)
  have h₂ : (C l.β' * l.Y a).natDegree < (l.η*l.D a).natDegree := by
    have hn : l.D a ≠ 0 := (hl.1.DY_ne ha hg (by norm_num : (-1 : ℝ) ≠ 0)).1
    rw [natDegree_mul (degreeErrors _ _ _ ha hg hl).2.2.1 hn,hl.dD ha hg]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have hu := (hl.high ha hg hd).1
  have h := congrArg leadingCoeff hl.2.2.2
  rw [leadingCoeff_add_of_degree_lt (degree_lt_degree h₂),l.D_eq,leadingCoeff_mul,
    G,leadingCoeff_mul,negArg_leading,hu,e.R_odd.neg_one_pow,leadingCoeff_mul,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree h₁),leadingCoeff_mul,leadingCoeff_mul,
    leadingCoeff_C,leadingCoeff_X] at h
  linear_combination h

theorem FiniteData.ok.uw_degree (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) : (l.u*l.core.w).natDegree = e.p₀ a + 1 := by
  obtain ⟨hu,hw,_⟩ := hl.high ha hg hd
  rw [natDegree_mul hl.u_ne hl.w_ne,hu,hw,hg.pR ha]

theorem norm_min {q : RPoly} {j : ℕ} (hq : q ≠ 0) (hd : q.natDegree = 2*j+1) :
    Astar j ≤ meetSq q / q.leadingCoeff^2 := by
  have hn := leadingCoeff_ne_zero.mpr hq
  have hm : (C (q.leadingCoeff⁻¹)*q).Monic := by
    rw [Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hn]
  have h := (normMinimum j).2.2.2.2.2 _ hm (by rw [natDegree_C_mul (inv_ne_zero hn),hd])
  rw [meetSq,negArg_mul,negArg_C,mul_mul_mul_comm,← map_mul,meet_scale] at h
  rwa [meetSq,div_eq_inv_mul,← inv_pow,sq]

end CriticalFeedback.Reflection
