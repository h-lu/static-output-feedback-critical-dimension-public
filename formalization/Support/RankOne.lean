module

public import Support.Moving

/-! Section 6.3. Limiting derivative coordinates and the primitive-row test. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology Matrix

namespace CriticalFeedback.Four

abbrev Sheet := ℝ → Fin 4 → ℂ

def twoJets (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (u : ℝ) : Prop :=
  (∀ᶠ n in atTop, DifferentiableAt ℝ (f n) u ∧ DifferentiableAt ℝ (deriv (f n)) u) ∧
  DifferentiableAt ℝ g u ∧ DifferentiableAt ℝ (deriv g) u ∧
  Tendsto (fun n => f n u) atTop (𝓝 (g u)) ∧
  Tendsto (fun n => deriv (f n) u) atTop (𝓝 (deriv g u)) ∧
  Tendsto (fun n => deriv (deriv (f n)) u) atTop (𝓝 (deriv (deriv g) u))

/-- (6.17) as a local identity on sheets. β here denotes the b_i coordinate,
distinct from the second variation matrix beta of Section 5. -/
def pivotData {p : ℕ} (w : Family p) (r : Fin 4) (h α β : Sheet) : Prop :=
  ∃ H A B : ℕ → Sheet,
    OnSheets (fun u =>
      pairs (h u) ∧ pairs (α u) ∧ pairs (β u) ∧
      (∀ i, h u i ≠ 0 ∧
        twoJets (fun n x => H n x i) (fun x => h x i) u ∧
        twoJets (fun n x => A n x i) (fun x => α x i) u ∧
        twoJets (fun n x => B n x i) (fun x => β x i) u) ∧
      ∀ᶠ n in atTop, ∀ᶠ x in 𝓝 u, ∀ i j,
        let P := w.R n r
        values (w.Y n) x i j = H n x i *
          (Complex.ofReal ((P j).eval x) +
           w.ε n * A n x i * Complex.ofReal ((rowDeriv P j).eval x) +
           w.ε n * B n x i * Complex.ofReal ((rowDeriv (rowDeriv P) j).eval x)))

def pivotChoice (p : ℕ) (R : Rows) (r : Fin 4) : Prop :=
  R r ≠ 0 ∧ (p % 4 = 2 → (∃ i, i ≠ 0 ∧ R i ≠ 0) → r ≠ 0)

def PivotExtraction : Prop :=
  ∀ (a p : ℕ) (w : Family p) (R : Rows),
    first a p ∨ second a p → w.Normal a → w.limits a R → w.Small →
    delta R = 0 ∧ ∃ (φ : ℕ → ℕ) (r : Fin 4) (h α β : Sheet),
      StrictMono φ ∧ pivotChoice p R r ∧ Triple (R r 0) (R r 1) (R r 2) ∧
      rowW (R r) ≠ 0 ∧ pivotData (w.sub φ) r h α β ∧
      (¬ OnSheets (fun u => β u = 0) →
        OnSheets (fun u => 0 < theta u (h u) (fun i => h u i * β u i)))

def scaledContraction {p : ℕ} (w : Family p) (n : ℕ) : Row :=
  fun j => C ((w.smallScale n)⁻¹) * traceSum (w.Y n) (w.ε n) j

/-- Passage from the finite contraction to the two limiting scales.
The remainder and subsequential compactness tests apply to any normalized
family. Orthogonality of the limiting target requires the bad identity. -/
def ScaleLimits : Prop :=
  ∀ (a p : ℕ) (w : Family p), first a p ∨ second a p → w.Normal a →
    (w.Dominant → ∀ j, coeffLittleO atTop
      (fun n => traceSum (w.Y n) (w.ε n) j - C (w.ε n) * w.T 1 n j) w.largeScale) ∧
    (w.Small →
      Asymptotics.IsBigO atTop (fun n => rowNorm (scaledContraction w n)) (fun _ => (1 : ℝ)) ∧
      ∃ (φ : ℕ → ℕ) (k : ℕ) (L : Row), StrictMono φ ∧
        polyRowLimit k (scaledContraction w ∘ φ) L ∧
        (w.BadSequence a → polyRowLimit k (w.normalized w.smallScale ∘ φ) L ∧
          orthogonalRow (testBound a p) L))

/-- (6.18) and (6.19). The second case uses vanishing in the limit alone. -/
def RankOneFormulas : Prop :=
  ∀ (a p : ℕ) (w : Family p) (R : Rows) (r : Fin 4) (h α β : Sheet),
    first a p ∨ second a p → w.Normal a → w.limits a R → w.Small →
    pivotChoice p R r → rowW (R r) ≠ 0 → pivotData w r h α β →
    let P := R r
    (¬ OnSheets (fun u => β u = 0) →
      OnSheets (fun u => Tendsto
        (fun n => Complex.ofReal ((dot (scaledContraction w n)
          (cross (w.R n r) (rowDeriv (w.R n r)))).eval u)) atTop
        (𝓝 (Complex.ofReal ((rowW P).eval u)^2 / Δ u *
          theta u (h u) (fun i => h u i * β u i))))) ∧
    (OnSheets (fun u => β u = 0) →
      OnSheets (fun u => ∀ j,
        Tendsto (fun n => Complex.ofReal ((scaledContraction w n j).eval u)) atTop
          (𝓝 ((∏ i, h u i) / Δ u * Complex.ofReal ((rowW P).eval u) *
            quadratic u (α u) * Complex.ofReal ((P j).eval u)))))

def changes (f : RPoly) : ℕ :=
  Set.ncard {u : ℝ | inside u ∧ Odd (f.rootMultiplicity u)}

def SignChanges : Prop :=
  (∀ (k : ℕ) (f : RPoly), f ≠ 0 → Orthogonal k f → k+1 ≤ changes f) ∧
  (∀ (f W : RPoly), W ≠ 0 → StrictSign (fun u => f.eval u / W.eval u) →
    f ≠ 0 ∧ changes f ≤ W.natDegree)

/-- A full projective degree j is required in addition to affine primitivity.
The b=0, j=2 boundary case uses independence of the three entries. -/
def PrimitiveProducts : Prop :=
  ∀ (j b : ℕ) (P : Row), 2 ≤ j → rowBound j P →
    (∃ k, (P k).natDegree = j) → Primitive P → Triple (P 0) (P 1) (P 2) →
    (j ≤ b+1 ∨ (j = 2 ∧ b = 0)) →
    rowW P ≠ 0 ∧ (rowW P).natDegree ≤ 3*j-6 ∧
    ∀ f : RPoly, f.natDegree ≤ b+j → ∃ Q : Row, rowBound b Q ∧ f = dot P Q

def RankOneTest : Prop :=
  ∀ (a p : ℕ) (P L : Row) (h α : Sheet),
    first a p ∨ second a p → rowBound a P → Triple (P 0) (P 1) (P 2) →
    OnSheets (fun u => pairs (h u) ∧ pairs (α u) ∧ (∀ i, h u i ≠ 0) ∧
      ∀ j, Complex.ofReal ((L j).eval u) =
        (∏ i, h u i) / Δ u * Complex.ofReal ((rowW P).eval u) *
            quadratic u (α u) * Complex.ofReal ((P j).eval u)) →
    ∃ (g ℓ : RPoly) (P₀ : Row) (j : ℕ),
      P = (fun k => g * P₀ k) ∧ Primitive P₀ ∧ 2 ≤ j ∧ j ≤ a ∧
      rowBound j P₀ ∧ (∃ k, (P₀ k).natDegree = j) ∧
      rowW P = g^3 * rowW P₀ ∧ L = (fun k => ℓ * P₀ k) ∧
      ℓ ≠ 0 ∧ changes ℓ ≤ 3*j-6 ∧ ¬ orthogonalRow (testBound a p) L

def NonzeroSecondComponent : Prop :=
  ∀ (a p : ℕ) (w : Family p) (R : Rows) (r : Fin 4) (h α β : Sheet),
    first a p ∨ second a p → w.BadSequence a → w.limits a R → w.Small →
    pivotChoice p R r → rowW (R r) ≠ 0 → pivotData w r h α β →
    ¬ OnSheets (fun u => β u = 0) →
    OnSheets (fun u => 0 < theta u (h u) (fun i => h u i * β u i)) →
    second a p ∧ r = 0 ∧ (∀ i, i ≠ 0 → R i = 0) ∧
    (∃ j, (R 0 j).natDegree = a) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, c₁ * w.ε n ^ 2 ≤ |w.c n|) ∧
    Asymptotics.IsBigO atTop (fun n => rowNorm (tildeC p (w.s n) (w.R n))) w.ε

def SmallExclusion : Prop :=
  ∀ (a p : ℕ) (w : Family p), first a p ∨ second a p → w.Normal a → w.Small →
    ∃ n, ¬ bad (w.Y n) (w.ε n) (shift p (w.s n)) (w.c n)

end CriticalFeedback.Four
