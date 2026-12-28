module

public import Support.Exceptional

/-! Section 10.1. Small reciprocal roots and the normalized polynomials. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology Asymptotics
open scoped Classical

namespace CriticalFeedback.Reflection

def Esharp (a : ℕ) := reflect (r a) (E a)
def Qsharp (a : ℕ) := reflect (r a-2) (Q a)
def hSharp (e : Grades) (x : Core) := reflect e.ℓ (negArg x.h)
def unitFactor (a : ℕ) := C (μ a) * Esharp a - X^3 * Qsharp a
def basisOdd (a : ℕ) (e : Grades) (i : Fin e.ℓ) :=
  reflect (e.M a - 1) (T (e.M a - 2 - 2*i.val))

def Triangular : Prop :=
  ∀ (a : ℕ) (e : Grades), 1 ≤ a → e.ok a → Even e.ℓ →
    (unitFactor a).eval 0 = μ a ∧ μ a ≠ 0 ∧
    (∀ i, (basisOdd a e i).coeff (2*i.val+1) = 1 ∧
      ∀ k < 2*i.val+1, (basisOdd a e i).coeff k = 0) ∧
    (∀ x : Core, x.ok e →
      E a * x.D a (-1) + B a * x.Y a (-1) = negArg x.h ∧
      Esharp a * x.barD e a (-1) =
        unitFactor a * x.barY e a (-1) + X^(2*r a+1) * hSharp e x ∧
      ∃ b : Fin e.ℓ → ℝ, let Y := x.barY e a (-1)
        C (1/2 : ℝ) * (Y - negArg Y) = ∑ i, C (b i) * basisOdd a e i) ∧
    (∃ w : Fin (e.gap-1) → ℝ, ∀ x : Core, x.ok e →
      let D := x.barD e a (-1)
      D.coeff (e.gap-1) = ∑ i, w i * D.coeff i.val) ∧
    (∀ l : FiniteData, l.ok a e → l.rigid a e → (hSharp e l.core).eval 0 ≠ 0)

def unitScale (ρ : ℝ) (f : RPoly) : RPoly :=
  C (coeffNorm (dilate ρ f))⁻¹ * dilate ρ f

def piScale (a : ℕ) (e : Grades) (y χ : Weights a) (ρ : ℝ) (v : Chart) : RPoly :=
  C (ρ / v.core.T e a (-1) ρ) * dilate ρ (v.bigPi a e y χ ρ (-1))

def atC (f : RPoly) (z : ℂ) : ℂ := f.eval₂ Complex.ofRealHom z

def SmallRoots : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Chart) (l : FiniteData),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    recovered a e y χ ρ v l → l.ok a e → l.rigid a e →
    (l.core.barD e a (-1)).rootMultiplicity 0 = e.gap ∧
    (l.core.barW e).coeff 0 ≠ 0 ∧
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ i in atTop,
      let D := ((v i).core.barD e a (-1)).map Complex.ofRealHom
      (D.roots.filter (fun z => ‖z‖ < δ)).card = e.gap ∧
      ∀ z : ℂ, D.eval z = 0 → ‖z‖ < δ → ‖z‖ ≤ B * ρ i

def SharpLimit (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Chart) (c D : RPoly) : Prop :=
  let H := Hsharp c D
  let Tρ := fun i => (v i).core.T e a (-1) (ρ i)
  let f := fun i => (v i).core
  coeffNorm c = 1 ∧ coeffNorm D = 1 ∧
  PolyLimit e.g (fun i => unitScale (ρ i) ((f i).barC e)) c ∧
  PolyLimit (e.M a) (fun i => unitScale (ρ i) ((f i).barD e a (-1))) D ∧
  PolyLimit (e.g+2*e.M a)
    (fun i => C (Tρ i)⁻¹ * dilate (ρ i) ((f i).H e a (-1))) H ∧
  (∃ u : ℝ, 0 < u ∧ Tendsto (fun i => (v i).normN a e (-1) / ((ρ i)^e.g * Tρ i))
    atTop (𝓝 u)) ∧
  PolyLimit (e.g+2*e.M a)
    (fun i => piScale a e y χ (ρ i) (v i)) (piStar a M H) ∧
  sharpCond a e M c D ∧ applyMom a M (X^e.g * H) ≠ 0

/-- (10.2)–(10.5). The polynomial Π is rescaled by ρ/Tρ. -/
def SharpExtraction : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Chart) (l : FiniteData),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    recovered a e y χ ρ v l → l.ok a e → l.rigid a e →
    ∃ (φ : ℕ → ℕ) (c D : RPoly), StrictMono φ ∧
      SharpLimit a e M y χ (ρ ∘ φ) (v ∘ φ) c D

/-- Formula (10.4) as an actual polynomial identity for the node rule. -/
def DividedDifference : Prop :=
  ∀ (a : ℕ) (M : Moments ℝ a) (y χ : Weights a) (H : RPoly),
    Rule a M y χ → H.natDegree ≤ 40*d a →
    piStar a M H = ∑ i, C (χ i) * divided H (y i)

end CriticalFeedback.Reflection
