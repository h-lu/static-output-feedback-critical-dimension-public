module

public import Support.Moments

/-! Section 7. Pair coordinates, Bézout data, and the reflected normal. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Reflection

def d (a : ℕ) := 2*a
def r (a : ℕ) := 3*d a - 2
def L (a : ℕ) := 3*a - 1
def p (a : ℕ) := 4*a - 1
def n (a : ℕ) := 3*p a
abbrev N (a : ℕ) := 3 + p a
abbrev Three (a : ℕ) := BasisMat ℝ 3 (p a)

/-- Coordinates of the monomial basis of P_d ⊕ P_d. -/
def topBasis (a : ℕ) (i : Fin (N a)) : RPoly :=
  if i.val ≤ d a then X^i.val else 0

def bottomBasis (a : ℕ) (i : Fin (N a)) : RPoly :=
  if i.val ≤ d a then 0 else X^(i.val-(d a+1))

def F (a : ℕ) (Y : Three a) : Row :=
  fun j => ∑ i, C (Y i j) * topBasis a i

def G (a : ℕ) (Y : Three a) : Row :=
  fun j => ∑ i, C (Y i j) * bottomBasis a i

def PairFrame (a : ℕ) (f g : Row) : Prop :=
  rowBound (d a) f ∧ rowBound (d a) g ∧
    ∀ v : Fin 3 → ℝ, dot f (C ∘ v) = 0 → dot g (C ∘ v) = 0 → v = 0

def PairCoordinates : Prop :=
  ∀ a, 1 ≤ a → p a = 2*d a-1 ∧ n a = 2*r a+1 ∧ N a = 2*(d a+1) ∧
    (∀ Y : Three a, Frame Y ↔ PairFrame a (F a Y) (G a Y)) ∧
    (∀ f g : Row, rowBound (d a) f → rowBound (d a) g →
      ∃! Y : Three a, f = F a Y ∧ g = G a Y)

def hat (j : ℕ) : RPoly := (S j).comp (X^2 + 3)
def μ (a : ℕ) : ℝ := (S (L a)).eval 3
def E (a : ℕ) := hat (L a)
def Q (a : ℕ) := hat (L a-1)
def A (a : ℕ) := -hat (L a-2) + C (μ a) * X * Q a
def B (a : ℕ) := Q a - C (μ a) * X * E a

def Bezout : Prop :=
  ∀ a, 1 ≤ a →
    A a * E a + B a * Q a = 1 ∧ IsCoprime (A a) (B a) ∧
    (E a).natDegree = r a ∧ (Q a).natDegree = r a - 2 ∧
    (B a).natDegree = r a + 1 ∧
    ∀ f : RPoly, f.natDegree ≤ n a →
      ∃! Y : RPoly × RPoly, Y.1.natDegree ≤ r a ∧ Y.2.natDegree ≤ r a ∧
        A a * Y.1 + B a * Y.2 = f

def moveRow (t : ℝ) (f : Row) : Row := dilate t ∘ f

def normalRhs (a : ℕ) (lam : ℝ) (f g : Row) : Row :=
  fun j => Q a * dilate lam (f j) - E a * dilate lam (g j)

/-- Equation (7.3), multiplied by the indeterminate. -/
def NormalEquation (a : ℕ) (lam : ℝ) (f g U : Row) (κ : ℝ) : Prop :=
  dot U f = 0 ∧ dot U g = 0 ∧
  ∀ j, cross U (moveRow lam U) j = X * C κ * normalRhs a lam f g j

def noNormal (a : ℕ) (lam : ℝ) : Prop :=
  ∀ f g : Row, PairFrame a f g →
    ∀ U : Row, rowBound (2*d a) U → U ≠ 0 →
    ∀ κ : ℝ, ¬ NormalEquation a lam f g U κ

def admissible (a : ℕ) (lam : ℝ) : Prop :=
  lam < 0 ∧ lam ≠ -1 ∧ noNormal a lam

/-- Lemma 7.2. Both sides of −1, one neighborhood before all data. -/
def NormalExclusion : Prop :=
  ∀ a, 1 ≤ a → ∀ᶠ lam in 𝓝[≠] (-1 : ℝ), admissible a lam

def Undeformed : Prop :=
  ∀ a, 1 ≤ a → ∀ (lam : ℝ) (f g : Row), PairFrame a f g →
    let H := cross f g
    ∃ h k : RPoly,
      X*h = dot H (moveRow lam f) ∧ X*k = dot H (moveRow lam g) ∧
      h.natDegree ≤ r a ∧ k.natDegree ≤ r a ∧
      ∀ c : ℝ, A a * h + B a * k = C c →
        h = C c * E a ∧ k = C c * Q a ∧ NormalEquation a lam f g H c

/-- Translated semicircle on −5 < v < −1. -/
def shiftedMoment (f : RPoly) : ℝ := moment (f.comp (X - 3))

def shiftedOrthogonal (k : ℕ) (f : RPoly) : Prop :=
  ∀ g : RPoly, g.natDegree ≤ k → shiftedMoment (f * g) = 0

def normalMoment (I J : Row) : Row :=
  fun k => cross I (rowDeriv I) k - X * cross J (rowDeriv J) k

def NormalLimit : Prop :=
  ∀ (a : ℕ) (lam κ : ℕ → ℝ) (Y : ℕ → Three a) (U : ℕ → Row)
    (Y₀ : Three a) (U₀ : Row),
    1 ≤ a → Tendsto lam atTop (𝓝[≠] (-1)) →
    (∀ i, Y i ∈ stiefel 3 (N a) ∧ rowBound (2*d a) (U i) ∧ rowNorm (U i) = 1 ∧
      NormalEquation a (lam i) (F a (Y i)) (G a (Y i)) (U i) (κ i)) →
    Tendsto Y atTop (𝓝 Y₀) → polyRowLimit (2*d a) U U₀ →
      let I := evenPart ∘ U₀
      let J := oddPart ∘ U₀
      Asymptotics.IsBigO atTop κ (fun _ => (1 : ℝ)) ∧
      (∀ D ∈ ({evenPart ∘ F a Y₀, oddPart ∘ F a Y₀,
               evenPart ∘ G a Y₀, oddPart ∘ G a Y₀} : Set Row),
        dot I D = 0 ∧ dot J D = 0) ∧
      (∀ k, shiftedOrthogonal (2*a-2) (normalMoment I J k))

def NormalMomentTest : Prop :=
  ∀ (a : ℕ) (I J D : Row), 1 ≤ a → rowBound a D → dot I D = 0 → dot J D = 0 →
    (∀ k, shiftedOrthogonal (2*a-2) (normalMoment I J k)) →
    dot (normalMoment I J) (cross D (rowDeriv D)) =
      (dot I (rowDeriv D))^2 - X * (dot J (rowDeriv D))^2 ∧
    ∀ i, let w := fun j => C ((D j).coeff i)
         dot I w = 0 ∧ dot J w = 0

/-- Theorem 7.1 includes a=1, p=3. -/
def ReflectedPair : Prop :=
  ∀ a p' : ℕ, 1 ≤ a → p' = 4*a-1 →
    ∃ R : Mat RF 3 (3+p'), rationalTest R

end CriticalFeedback.Reflection
