module

public import Support.Positive
public import Support.Grassmann
public import Support.RankOne
public import Support.ReflectChoice

/-! Reading root for all open interfaces. No import from Challenge or Solution. -/
@[expose] public section
noncomputable section

namespace CriticalFeedback

/-- Guard partition. Overlap inside the disjunction of negative cases is allowed. -/
def CoveredCases : Prop :=
  ∀ m p : ℕ, 1 ≤ m → 1 ≤ p →
    let s := min m p
    let q := max m p
    let pow := ∃ k : ℕ, q+1 = 2^k
    let yes := s = 1 ∨ (s = 2 ∧ pow)
    let no := s = 3 ∨ (Even m ∧ Even p) ∨ (s = 2 ∧ ¬ pow)
    ¬ (yes ∧ no) ∧ (yes ∨ no ↔ s ≤ 3 ∨ (Even m ∧ Even p)) ∧
    (¬ (yes ∨ no) ↔ 4 ≤ m ∧ 4 ≤ p ∧ (Odd m ∨ Odd p))

/-- The second four-point branch first occurs at p=6.
The reflection branch already occurs at p=3. -/
def ThreeBranches : Prop :=
  ∀ p : ℕ, 3 ≤ p →
    (∃ a, Four.first a p) ∨ (∃ a, Four.second a p) ∨
      (∃ a : ℕ, 1 ≤ a ∧ p = 4*a-1)

def ThreeCertificates : Prop :=
  ∀ p : ℕ, 3 ≤ p →
    (∃ (K : Mat RPoly (3+p) p) (σ : ℝ), ComplementTest K σ) ∨
      (∃ R : Mat RF 3 (3+p), rationalTest R)

def ThreeMargin : Prop :=
  ∀ (p : ℕ) (hm : 0 < 3) (hp : 0 < p), 3 ≤ p → BothOrders 3 p hm hp

end CriticalFeedback
