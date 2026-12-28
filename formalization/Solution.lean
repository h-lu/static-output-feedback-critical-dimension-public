module

public import Statement
public import Solution.PrincipalCases

/-! # Critical dimension classification for real static output feedback -/
public section

namespace CriticalFeedback

open Matrix Polynomial Filter Topology

/-- Theorem 1.1, including (1.1), the arithmetic criterion and (1.2).
One dense open set works for all targets. The negative open set may depend
on M and must work simultaneously for every real gain. -/
theorem theorem_1_1 :
    ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
      0 < Degree.count m p ∧
      Degree.count m p * (∏ i ∈ Finset.range m, (p+i).factorial) =
        (m*p).factorial * (∏ i ∈ Finset.range m, i.factorial) ∧
      (Dense (stabilizable m p hm hp) ↔ Odd (Degree.count m p)) ∧
      (Odd (Degree.count m p) ↔ min m p = 1 ∨
        (min m p = 2 ∧ ∃ j : ℕ, 2 ≤ j ∧ max m p = 2 ^ j - 1)) ∧
      (Odd (Degree.count m p) →
        ∃ V : Set (Plant m p), IsOpen V ∧ Dense V ∧
          ∀ S ∈ V, ∀ T : Polynomial ℝ, T.Monic → T.natDegree = m * p →
            ∃ K : Gain m p, (closedLoop S K).charpoly = T) ∧
      (Even (Degree.count m p) →
        ∀ M : ℝ, 0 < M → ∃ U : Set (Plant m p), U.Nonempty ∧ IsOpen U ∧
          ∀ S ∈ U, ∀ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop S K) > M) := by
  intro m p hm hp
  exact ⟨Degree.count_pos m p, Degree.count_product m p,
    Classification.dense_iff_odd hm hp, (Classification.arithmeticBridge m p hm hp).2.1,
    Classification.assignment_of_odd hm hp, Classification.evenMargin m p hm hp⟩

/-- The paragraph following Theorem 1.1 and its density consequences.
The stable open-loop subset is present in both classes. -/
theorem density_classification :
    ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
      IsOpen (stabilizable m p hm hp) ∧
      (stableOpenLoop m p hm hp).Nonempty ∧
      IsOpen (stableOpenLoop m p hm hp) ∧
      stableOpenLoop m p hm hp ⊆ stabilizable m p hm hp ∧
      (Dense (stabilizable m p hm hp) ↔ min m p = 1 ∨
        (min m p = 2 ∧ ∃ j : ℕ, 2 ≤ j ∧ max m p = 2 ^ j - 1)) ∧
      (¬ Dense (stabilizable m p hm hp) ↔ Even (Degree.count m p)) := by
  intro m p hm hp
  obtain ⟨hs, ho, hi⟩ := Bridge.openLoopExamples m p hm hp
  obtain ⟨_, _, hd, hp', _, _⟩ := theorem_1_1 m p hm hp
  exact ⟨isOpen_stabilizable hm hp, ⟨_, hs⟩, ho, hi,
    hd.trans hp', (not_congr hd).trans Nat.not_odd_iff_even⟩

/-- Corollary 1.2. The odd hypothesis tests only real base points.
The even witness has no complex base point and omits every scalar multiple
of t^(mp) on every real plane, including the zero polynomial. -/
theorem corollary_1_2 :
    ∀ m p : ℕ, 0 < m → 0 < p →
      (Odd (Degree.count m p) →
        ∀ V : Mat RPoly m (m+p), Admissible V → BaseFree V →
          ∀ T : RPoly, T ≠ 0 → T.natDegree ≤ m*p →
            ∃ (Y : BasisMat ℝ m p) (c : ℝ),
              Frame Y ∧ c ≠ 0 ∧ planeDet V Y = C c * T) ∧
      (Even (Degree.count m p) →
        ∃ V : Mat RPoly m (m+p), Admissible V ∧ BaseFree (Degree.complexRows V) ∧
          ∀ Y : BasisMat ℝ m p, Frame Y → OffLine (planeDet V Y) (X ^ (m*p))) := by
  intro m p hm hp
  exact ⟨Bridge.oddPolynomial m p hm hp, Classification.evenWitness m p hm hp⟩

end CriticalFeedback
