module

public import Support.Charts

/-! Section 8.4. Uniform bounds independent of the small parameters and
coefficient limits at fixed grades. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Reflection

def T (i : ℕ) : RPoly := X^(i%2) * hat (i/2)
def lowerT (i : ℕ) : RPoly := if i < 2 then 0 else T (i-2)

def firstIndex (a : ℕ) (e : Grades) (i : ℕ) : ℕ :=
  e.p₀ a + if Even e.ℓ then (if Even i then 0 else 3) else (if Even i then 1 else 2)

def Lowering : Prop :=
  ∀ (a : ℕ) (e : Grades) (x : Core) (lam : ℝ),
    1 ≤ a → e.ok a → x.ok e → lam ≠ 0 →
    let Y := x.Y a lam
    let D := x.D a lam
    Y ≠ 0 ∧ D ≠ 0 ∧
    (∃ c : ℕ → ℝ, (∀ i, i < firstIndex a e i → c i = 0) ∧
      Y = ∑ i ∈ Finset.range (e.M a), C (c i) * T i ∧
      D = C (μ a) * X * Y - ∑ i ∈ Finset.range (e.M a), C (c i) * lowerT i) ∧
    ∃ δ : ℕ, δ ≤ e.gap ∧ Y.natDegree = e.p₀ a + δ ∧
      D.natDegree = Y.natDegree+1 ∧ D.natDegree + e.gap = e.M a + δ

def UniformCore : Prop :=
  ∀ (a : ℕ) (e : Grades), 1 ≤ a → e.ok a →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ lam : ℝ, |lam + 1| < 1/2 → ∀ x : Core, x.ok e →
        c ≤ coeffNorm (x.D a lam) ∧ coeffNorm (x.D a lam) ≤ B ∧
        c ≤ coeffNorm (x.Y a lam) ∧ coeffNorm (x.Y a lam) ≤ B ∧
        c ≤ coeffNorm (truncation e.gap (x.barD e a lam)) ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < 1 → c * ρ^(e.g+4*e.ℓ+4) ≤ x.T e a lam ρ

def MomentSeparation : Prop :=
  ∀ (a : ℕ) (M : Moments ℝ a) (e : Grades),
    1 ≤ a → Positive a M → e.ok a →
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ lam : ℝ, |lam+1| < δ →
      ∀ f g : RPoly, f.natDegree ≤ e.g → g.natDegree ≤ e.M a →
        coeffNorm f = 1 → coeffNorm g = 1 →
        ∃ k : ℕ, k ≤ e.g ∧ c ≤ |applyMom a M (X^k * (f * g * dilate lam g))|

/-- (8.10) and (8.15), with one uniform constant for the high and low
coefficients, the norm lower bound, and the bounds on π and β. -/
def Bounds : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    ∃ δ B : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < B ∧
      ∀ ρ lam : ℝ, 0 < ρ → ρ < δ → |lam+1| < δ →
        ∀ v : Chart, v.ok a e y χ ρ lam →
          let N₀ := v.normN a e lam
          let H := v.core.H e a lam
          (∀ i : ℕ, 1 ≤ i → i ≤ K₀ a →
            |v.high a e lam i - ρ^(i-1) * applyMom a M (X^(i-1) * dilate ρ H)| ≤ B*ρ^(K₀ a)) ∧
          coeffNorm (truncation e.s₀ (v.scaled a e lam) - reflect e.s₀ v.π₀) ≤ B*ρ^(K₀ a) ∧
          0 < N₀ ∧ ρ^e.g * v.core.T e a lam ρ ≤ B*N₀ ∧
          coeffNorm v.π₀ ≤ B*N₀ ∧ |v.β| ≤ B*N₀^2

def ClosedDivisibility : Prop :=
  ∀ (m n : ℕ) (P Q : ℕ → RPoly) (f g : RPoly),
    PolyLimit m P f → PolyLimit n Q g → f ≠ 0 →
    (∀ᶠ i in atTop, P i ∣ Q i) → f ∣ g

/-- The four quantities normalized before taking λ → −1 at fixed ρ. -/
structure Scaled where
  core : Core
  u : RPoly
  π₀ : RPoly
  β : ℝ
  inv : ℝ

def normalize (a : ℕ) (e : Grades) (lam : ℝ) (v : Chart) : Scaled :=
  let N₀ := v.normN a e lam
  ⟨v.core, C N₀⁻¹ * v.scaled a e lam, C N₀⁻¹ * v.π₀, v.β/N₀^2, N₀⁻¹⟩

def firstLimit (a : ℕ) (e : Grades) (y χ : Weights a) (ρ : ℝ)
    (lam : ℕ → ℝ) (v : ℕ → Chart) (l : Scaled) : Prop :=
  Tendsto lam atTop (𝓝[≠] (-1)) ∧
  (∀ i, admissible a (lam i) ∧ (v i).ok a e y χ ρ (lam i)) ∧
  (∀ᶠ i in atTop, 0 < (v i).normN a e (lam i)) ∧
  let f := fun i => normalize a e (lam i) (v i)
  coreLimit e (fun i => (v i).core) l.core ∧
  PolyLimit (e.s₀+K₀ a) (fun i => (f i).u) l.u ∧
  PolyLimit e.s₀ (fun i => (f i).π₀) l.π₀ ∧
  Tendsto (fun i => (f i).β) atTop (𝓝 l.β) ∧ Tendsto (fun i => (f i).inv) atTop (𝓝 l.inv)

def fromFirst (a : ℕ) (e : Grades) (y χ : Weights a) (ρ : ℝ) (l : Scaled) : Prop :=
  ∃ lam v, firstLimit a e y χ ρ lam v l

def recover (a : ℕ) (e : Grades) (l : Scaled) : Chart :=
  ⟨l.core, C (((-1 : ℝ)^(e.M a) * l.inv)⁻¹) * l.u,
    C (l.inv⁻¹) * l.π₀, l.β / l.inv^2⟩

def FixedScale : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ (lam : ℕ → ℝ) (v : ℕ → Chart), Tendsto lam atTop (𝓝[≠] (-1)) →
        (∀ i, admissible a (lam i) ∧ (v i).ok a e y χ ρ (lam i)) →
        ∃ (φ : ℕ → ℕ) (l : Scaled), StrictMono φ ∧
          firstLimit a e y χ ρ (lam ∘ φ) (v ∘ φ) l) ∧
      ∀ l, fromFirst a e y χ ρ l →
        l.core.ok e ∧ coeffNorm l.u = 1 ∧ 0 ≤ l.inv ∧
        (l.inv = 0 → l.u.natDegree ≤ e.s₀) ∧
        (0 < l.inv → (recover a e l).ok a e y χ ρ (-1) ∧
          normalize a e (-1) (recover a e l) = l)

end CriticalFeedback.Reflection
