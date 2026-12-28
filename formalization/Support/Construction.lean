module

public import Support.Last

/-! # Parameter quantifiers for Proposition 15.2 and application to (2.5) -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical

namespace CriticalFeedback.Dilation

def multiplier (d : Size) (q : ℝ) := if d.centered then q else Move.theta d q
def offset (d : Size) (γ q : ℝ) := if d.centered then 0 else Move.center γ q

def AvoidAdjacent : Prop :=
  ∀ d : Size, d.allowed →
    ∃ B : ℝ, 0 < B ∧ ∀ γ : ℝ, B < |γ| →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : ℝ, validQ q → |q+1| < ρ →
        validQ (multiplier d q) ∧ ¬ adjacent d (multiplier d q) (offset d γ q)

def succeeds (d : Size) (θ c ε : ℝ) : Prop :=
  ∀ c₀ : ℝ, Bridge.Missing (d.L-d.a : ℕ) (matrix d c₀ θ c ε)

/-- In particular, the ε threshold cannot depend on a frame or on a gain. -/
def UniformChoice : Prop :=
  ∀ d : Size, d.allowed →
    ∃ B : ℝ, 0 < B ∧ ∀ γ : ℝ, B < |γ| →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : ℝ, validQ q → |q+1| < ρ →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      succeeds d (multiplier d q) (offset d γ q) ε

def DilationConstruction : Prop :=
  ∀ d : Size, d.valid →
    (d.e = 0 ∨ (d.e = 1 ∧ ((Odd d.a ∧ Even d.b) ∨
      (2 ≤ d.a ∧ d.a ≤ d.b ∧ d.a % 2 = d.b % 2)))) →
    ∃ θ c : ℝ, validQ θ ∧ (d.centered → c = 0) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), succeeds d θ c ε

end CriticalFeedback.Dilation
