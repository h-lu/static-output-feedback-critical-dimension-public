module

public import Support.ChartBounds

/-! Section 8.4. The first limit is taken separately at each fixed ρ. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology Asymptotics

namespace CriticalFeedback.Reflection

/-- The input to Proposition 9.1. β' has absorbed the limiting factor
λ^(2M+1). The normalizing unit norm belongs to the limiting polynomial u. -/
structure FiniteData where
  core : Core
  u : RPoly
  β' : ℝ
  η : RPoly

namespace FiniteData
variable (l : FiniteData)

def D (a : ℕ) := l.core.D a (-1)
def Y (a : ℕ) := l.core.Y a (-1)
def G := l.u * negArg l.u

def ok (a : ℕ) (e : Grades) : Prop :=
  l.core.ok e ∧ coeffNorm l.u = 1 ∧ l.u.natDegree ≤ e.R ∧
  l.G * l.core.w = C l.β' * l.Y a + l.η * l.D a

def δ (a : ℕ) (e : Grades) := (l.Y a).natDegree - e.p₀ a
def errU (e : Grades) := e.R - l.u.natDegree
def errW (e : Grades) := e.j - l.core.w.natDegree

def rigid (a : ℕ) (e : Grades) : Prop :=
  Even e.ℓ ∧ l.δ a e = 0 ∧ (l.Y a).natDegree = e.p₀ a ∧
  l.u.natDegree = e.R ∧ l.core.w.natDegree = e.j ∧
  ∃ c : ℝ, c ≠ 0 ∧ l.Y a = C c * hat (e.p₀ a / 2)

end FiniteData

def iterated (a : ℕ) (e : Grades) (y χ : Weights a) (ρ : ℕ → ℝ)
    (v : ℕ → Scaled) (l : FiniteData) : Prop :=
  Tendsto ρ atTop (𝓝[>] 0) ∧
  (∀ i, 0 < ρ i ∧ fromFirst a e y χ (ρ i) (v i)) ∧
  coreLimit e (fun i => (v i).core) l.core ∧
  PolyLimit (e.s₀+K₀ a) (fun i => (v i).u) l.u ∧
  Tendsto (fun i => (v i).β) atTop (𝓝 (-l.β')) ∧ l.ok a e

def FiniteLimit : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    ∀ (ρ : ℕ → ℝ) (v : ℕ → Scaled), Tendsto ρ atTop (𝓝[>] 0) →
    (∀ i, 0 < ρ i ∧ fromFirst a e y χ (ρ i) (v i)) →
      (∀ j : ℕ, e.g+1 < j →
        Tendsto (fun i => (v i).u.coeff (e.s₀+j)) atTop (𝓝 0)) ∧
      ∃ (φ : ℕ → ℕ) (l : FiniteData), StrictMono φ ∧
        iterated a e y χ (ρ ∘ φ) (v ∘ φ) l

/-- Data available at λ=−1 only after nonvanishing of the top normalized
coefficient. No second-stage convergence of the unnormalized u is assumed. -/
def recovered (a : ℕ) (e : Grades) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Chart) (l : FiniteData) : Prop :=
  let norm := fun i => (v i).normN a e (-1)
  let scale := fun i => (ρ i)^e.g * (v i).core.T e a (-1) (ρ i)
  Tendsto ρ atTop (𝓝[>] 0) ∧
  (∀ᶠ i in atTop, 0 < ρ i ∧ (v i).ok a e y χ (ρ i) (-1) ∧ 0 < norm i) ∧
  IsBigO atTop norm scale ∧ IsBigO atTop scale norm ∧
  coreLimit e (fun i => (v i).core) l.core ∧
  PolyLimit (e.s₀+K₀ a) (fun i => (normalize a e (-1) (v i)).u) l.u ∧
  Tendsto (fun i => (v i).high a e (-1) (e.g+1) / norm i) atTop (𝓝 (l.u.coeff e.R)) ∧
  l.u.coeff e.R ≠ 0

def ExactScale : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Scaled) (l : FiniteData),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    iterated a e y χ ρ v l → l.u.natDegree = e.R →
    (∀ᶠ i in atTop, 0 < (v i).inv) ∧
    recovered a e y χ ρ (fun i => recover a e (v i)) l

/-- Failures arbitrarily close to zero from above would first
give a scalar chart at fixed ρ and admissible λ. -/
def DeformationLimit : Prop :=
  ∀ (a : ℕ) (M : Moments ℝ a) (y χ : Weights a) (ρ lam : ℝ),
    1 ≤ a → Rule a M y χ → 0 < ρ → admissible a lam →
    (∃ᶠ s in 𝓝[>] (0 : ℝ), ¬ nonconstantDet (matrix a (nodes a y χ ρ) lam s)) →
      ∃ (e : Grades) (v : Chart), e.ok a ∧ v.ok a e y χ ρ lam

end CriticalFeedback.Reflection
