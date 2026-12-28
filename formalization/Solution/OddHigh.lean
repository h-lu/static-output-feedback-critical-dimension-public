module

public import Solution.OddQuadratic

/-! # The only possible parameters for odd length before testing strict positivity -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem FiniteData.ok.odd_full (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Odd e.ℓ) (hd : l.δ a e = 3) {j : ℕ} (hj : 2*j = e.p₀ a+1) :
    ∃ c F Z : ℝ, c ≠ 0 ∧ C c*l.Y a = oddY j (μ a) F Z ∧ C c*l.Z a = oddZ j (μ a) F Z ∧
      Z = meetSq (l.u*l.core.w)/(l.u.leadingCoeff*l.core.w.leadingCoeff)^2 ∧
      Astar (j-1) ≤ Z ∧ 5/2 < Z ∧ F = (μ a)^2 * Z*(Z-1) ∧
      0 < oddK F Z ∧ l.η.natDegree = 2 ∧
      ∃ b B D : ℝ, b = l.β' / l.η.leadingCoeff ∧ l.η = C l.η.leadingCoeff * quad B D ∧
        b = -oddK F Z/Z ∧ D = B^2-μ a*B+3 := by
  obtain ⟨c,F,Z,hc,hy,hz,hr,ha',hZ⟩ := hl.odd_normal ha hg he hd hj
  have hb := (hg.basis_bounds ha).1
  have hn := (degreeErrors _ _ _ ha hg hl).2.2.1
  have hk := (hl.high ha hg (by omega)).2.2
  have ht := hl.odd_det ha hg hd (by omega) hy hz
  unfold Grades.R at hk
  have := Nat.odd_iff.mp he
  obtain ⟨hF,hK,hη⟩ := odd_forced (mu_three ha) hZ hn (by omega) ht
  exact ⟨c,F,Z,hc,hy,hz,hr,ha',hZ,hF,hK,hη,odd_small (mu_three ha) hZ hF hn hη ht⟩

theorem oddHigh : OddHigh := by
  intro a e l ha hg hl he hd j
  obtain ⟨c,F,Z,hc,hy,_,ht⟩ := hl.odd_full ha hg he hd (hg.p_odd ha he)
  exact ⟨c,F,Z,hc,hy,ht⟩

end CriticalFeedback.Reflection
