module

public import Support.Polynomials

/-! Section 3. Alternating determinants with an arbitrary nonzero tuple. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology

namespace CriticalFeedback.Two

def Admissible (d : ℕ) : Prop := 3 ≤ d ∧ ¬ ∃ k : ℕ, d = 2^k

def NegativeRoots (T : RPoly) : Prop :=
  ∀ z : ℂ, T.eval₂ Complex.ofRealHom z = 0 → z.im = 0 ∧ z.re < 0

def Target (d : ℕ) (T : RPoly) : Prop :=
  T.natDegree = 2*d-2 ∧ NegativeRoots T

/-- The domain of every law is P_d. Values outside it are immaterial. -/
def Operator (d : ℕ) (L : RPoly → RPoly) : Prop :=
  (∀ f : RPoly, f.natDegree ≤ d → (L f).natDegree ≤ d-1) ∧
  (∀ f g : RPoly, f.natDegree ≤ d → g.natDegree ≤ d →
    ∀ a b : ℝ, L (C a * f + C b * g) = C a * L f + C b * L g) ∧
  L 1 = 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ d →
    L (X^j) ≠ 0 ∧ (L (X^j)).natDegree = j-1

def bracket (L : RPoly → RPoly) (f g : RPoly) : RPoly := f * L g - g * L f

def alternating {ℓ : ℕ} (L : RPoly → RPoly) (h : Fin ℓ → RPoly) (f g : RPoly) : RPoly :=
  ∑ i, bracket L (h i * f) (h i * g)

def Data {ℓ : ℕ} (d k : ℕ) (h : Fin ℓ → RPoly) (f g : RPoly) : Prop :=
  1 ≤ k ∧ k ≤ d ∧ f.natDegree ≤ k ∧ g.natDegree ≤ k ∧ Independent f g ∧
    h ≠ 0 ∧ ∀ i, (h i).natDegree ≤ d-k

def Works (d ℓ : ℕ) (T : RPoly) (L : RPoly → RPoly) : Prop :=
  Operator d L ∧ ∀ (k : ℕ) (f g : RPoly) (h : Fin ℓ → RPoly),
    Data d k h f g → OffLine (alternating L h f g) T

/-- Lemma 3.1. One L is chosen before k, f, g and all factors. -/
def TupleExclusion : Prop :=
  ∀ d : ℕ, Admissible d → ∀ T : RPoly, Target d T →
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ L : RPoly → RPoly, Works d ℓ T L

def OddRootDescent : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ T : RPoly, Target d T →
    (oddPart T).natDegree = d-2 ∧ NegativeRoots (oddPart T) ∧
    (oddPart T).roots.toFinset.card = d-2

def perturb (ε : ℝ) (M : RPoly → RPoly) (f : RPoly) : RPoly :=
  sqSub (oddPart f) + C ε * (X * sqSub (M (evenPart f)) + sqSub (M (oddPart f)))

def step (d ℓ : ℕ) (T : RPoly) (M : RPoly → RPoly) : Prop :=
  (Odd d ∧ M = fun f => derivative f) ∨
  (Even d ∧ Admissible (d/2) ∧ Target (d/2) (oddPart T) ∧
    Works (d/2) (2*ℓ) (oddPart T) M)

def evenFactor {ℓ : ℕ} (h : Fin ℓ → RPoly) : RPoly := ∑ i, h i * negArg (h i)

def EvenFactorization : Prop :=
  ∀ (ℓ : ℕ) (h : Fin ℓ → RPoly) (f g : RPoly) (M : RPoly → RPoly),
    (h ≠ 0 → evenFactor h ≠ 0) ∧
    alternating (perturb 0 M) h f g =
      evenFactor h * sqSub (evenPart f * oddPart g - evenPart g * oddPart f) ∧
    (∀ ε, oddPart (alternating (perturb ε M) h f g) =
      C ε * oddPart (alternating (perturb 1 M) h f g))

def Descent : Prop :=
  ∀ (d k ℓ : ℕ) (h : Fin ℓ → RPoly) (f g T : RPoly) (M : RPoly → RPoly),
    Admissible d → Target d T → Data d k h f g →
    (∃ c : ℝ, alternating (perturb 0 M) h f g = C c * T) →
    f * negArg g = g * negArg f ∧
    ∃ (a F G : RPoly) (B D : Fin ℓ → RPoly),
      let s := max F.natDegree G.natDegree
      a ≠ 0 ∧ IsCoprime F G ∧ Independent F G ∧ 1 ≤ s ∧ s ≤ d/2 ∧
      f = a * sqSub F ∧ g = a * sqSub G ∧ (B ≠ 0 ∨ D ≠ 0) ∧
      (∀ i, (h i * a).natDegree ≤ d-2*s ∧ h i * a = sqSub (B i) + X * sqSub (D i) ∧
        (B i).natDegree ≤ d/2-s ∧ (D i).natDegree ≤ d/2-s) ∧
      oddPart (alternating (perturb 1 M) h f g) =
        alternating M B F G + alternating M D F G

/-- Both parts of each factor survive division by ε. A zero member is allowed. -/
def DoubledTest : Prop :=
  ∀ (d ℓ : ℕ) (T : RPoly) (M : RPoly → RPoly),
    Admissible d → Target d T → 1 ≤ ℓ → step d ℓ T M →
    ∀ (F G : RPoly) (B D : Fin ℓ → RPoly),
      let s := max F.natDegree G.natDegree
      Independent F G → s ≤ d/2 → (B ≠ 0 ∨ D ≠ 0) →
      (∀ i, (B i).natDegree ≤ d/2-s ∧ (D i).natDegree ≤ d/2-s) →
      let f := alternating M B F G + alternating M D F G
      OffLine f (oddPart T) ∧
      (Odd d → f = (∑ i, ((B i)^2 + (D i)^2)) * (F * derivative G - G * derivative F) ∧
        f ≠ 0 ∧ f.natDegree ≤ d-3)

def SmallPerturbation : Prop :=
  ∀ (d ℓ : ℕ) (T : RPoly) (M : RPoly → RPoly),
    Admissible d → Target d T → 1 ≤ ℓ → step d ℓ T M →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Works d ℓ T (perturb ε M)

def rows (p : ℕ) (L : RPoly → RPoly) : Mat RPoly 2 (2+p) :=
  let c := (L (X ^ (p+1))).leadingCoeff
  Matrix.of fun i j =>
    let q : RPoly := X ^ j.val
    (if i = 0 then q - C c⁻¹ * X * L q else L q).comp (X - 1)

def RowConversion : Prop :=
  ∀ p : ℕ, 0 < p → ¬ (∃ k : ℕ, p+1 = 2^k) →
    ∀ L, Works (p+1) 1 ((1 + X) ^ (2*p)) L →
      Excludes (rows p L) ∧
        ∀ Y : BasisMat ℝ 2 p, planeDet (rows p L) Y =
          (bracket L (column Y 0) (column Y 1)).comp (X - 1)

/-- Proposition 3.2, before the channel swap. -/
def TwoChannel : Prop :=
  ∀ p : ℕ, 0 < p → ¬ (∃ k : ℕ, p+1 = 2^k) →
    ∃ V : Mat RPoly 2 (2+p), Excludes V


def UnitData {ℓ : ℕ} (d k : ℕ) (h : Fin ℓ → RPoly) (f g : RPoly) : Prop :=
  Data d k h f g ∧ coeffDot k f f = 1 ∧ coeffDot k g g = 1 ∧
    coeffDot k f g = 0 ∧ (∑ i, coeffDot (d-k) (h i) (h i)) = 1

def NormalizeTuple : Prop :=
  ∀ (d k ℓ : ℕ) (h : Fin ℓ → RPoly) (f g : RPoly) (L : RPoly → RPoly),
    Operator d L → Data d k h f g →
    ∃ (b : Fin ℓ → RPoly) (F G : RPoly) (c : ℝ), UnitData d k b F G ∧
      c ≠ 0 ∧ alternating L b F G = C c * alternating L h f g

/-- A hypothetical failure produces both limiting equations, with the
odd part divided before passing to the limit and no lower bound on c. -/
def DividedLimit : Prop :=
  ∀ (d k ℓ : ℕ) (T : RPoly) (M : RPoly → RPoly),
    Admissible d → Target d T → 1 ≤ ℓ → step d ℓ T M →
    ∀ (ε : ℕ → ℝ) (b : ℕ → Fin ℓ → RPoly) (F G : ℕ → RPoly),
      Tendsto ε atTop (𝓝[>] 0) →
      (∀ n, UnitData d k (b n) (F n) (G n) ∧
        ∃ c : ℝ, alternating (perturb (ε n) M) (b n) (F n) (G n) = C c * T) →
      ∃ (φ : ℕ → ℕ) (h : Fin ℓ → RPoly) (f g : RPoly), StrictMono φ ∧
        UnitData d k h f g ∧ PolyLimit k (F ∘ φ) f ∧ PolyLimit k (G ∘ φ) g ∧
        (∀ i, PolyLimit (d-k) (fun n => b (φ n) i) (h i)) ∧
        alternating (perturb 0 M) h f g = 0 ∧
        ∃ t : ℝ, oddPart (alternating (perturb 1 M) h f g) = C t * oddPart T

end CriticalFeedback.Two
