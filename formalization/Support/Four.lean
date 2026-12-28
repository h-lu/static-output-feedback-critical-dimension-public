module

public import Support.Moments

/-! The four-point determinant, all parameter branches and polynomial traces. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology Matrix

namespace CriticalFeedback.Four

abbrev Frame3 (p : ℕ) := BasisMat ℝ 3 p
abbrev Bivar := Polynomial RPoly

def first (a p : ℕ) : Prop := 1 ≤ a ∧ (p = 4*a ∨ p = 4*a+1)
def second (a p : ℕ) : Prop := 2 ≤ a ∧ p = 4*a-2

def shift (p : ℕ) (s : ℝ) : ℝ := if p % 4 = 2 then s else 0

/-- The outer variable is z, the coefficient variable is t. These are
the three ε-coefficients of (5.1) applied to b. -/
def layers (b : Bivar) : Fin 3 → Bivar :=
  let z : Bivar := X
  let t : Bivar := C (X : RPoly)
  ![(z+t) * (z^2*t^2-1) * b, -(z-t) * (1-z^2) * (1-t^2) * b,
    8*z*(z+t)*(z*t+1) * derivative b]

def kernel (ε : ℝ) (b : Bivar) : Bivar :=
  layers b 0 + C (C ε) * layers b 1 + C (C (ε^2)) * layers b 2

def K (p : ℕ) (ε : ℝ) : Mat RPoly (3+p) p :=
  Matrix.of fun i j => (kernel ε (X ^ j.val)).coeff i.val

/-- Outer variable ε, coefficient variable t. -/
def polynomialK (p : ℕ) : Mat Bivar (3+p) p :=
  Matrix.of fun i j => ∑ r : Fin 3, monomial r.val ((layers (X ^ j.val) r).coeff i.val)

def determinants {p : ℕ} (Y : Frame3 p) : Bivar :=
  (beside ((Y.map C : Mat RPoly (3+p) 3).map C) (polynomialK p)).det

def bad {p : ℕ} (Y : Frame3 p) (ε σ c : ℝ) : Prop :=
  -complementaryDet Y (K p ε) = C c * (X - C σ) ^ (3*p)

def KernelEncoding : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ ε : ℝ, entriesLE 3 (K p ε) ∧
    (∀ j : Fin p, (kernel ε (X ^ j.val)).natDegree ≤ p+2) ∧
    (∀ Y : Frame3 p, (determinants Y).eval (C ε) = complementaryDet Y (K p ε) ∧
      (determinants Y).natDegree ≤ 2*p ∧
      ∀ i, ((determinants Y).coeff i).natDegree ≤ 3*p)

/-- Theorem 5.1. A single sufficiently small range works for all frames.
For the moving target the same s supplies the shift and the square root of ε. -/
def FourPoint : Prop :=
  (∀ a p : ℕ, first a p →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ComplementTest (K p ε) 0) ∧
  (∀ a p : ℕ, second a p →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ComplementTest (K p (s^2)) s)

/-- The outer variable is z and the coefficient variable is now u. -/
def quartic : Bivar := X^4 - C (X : RPoly) * X^2 + 1

/-- The trace of z^(-r) b(z) in (5.4), valid for any Laurent polynomial
encoded with common denominator z^r. -/
def trace (r : ℕ) (b : RPoly) : RPoly :=
  let inv : Bivar := C (X : RPoly) * X - X^3
  ((inv^r * b.map C) %ₘ quartic).coeff 3

def targetTrace {p : ℕ} (Y : Frame3 p) (σ : ℝ) : Row :=
  fun j => trace (2*p) ((X - C σ)^(3*p) * column Y j)

def term {p : ℕ} (Y : Frame3 p) (i : ℕ) : Row :=
  fun j => trace (2*p) (-((determinants Y).coeff i) * column Y j)

def traceSum {p : ℕ} (Y : Frame3 p) (ε : ℝ) : Row :=
  fun j => ∑ i ∈ Finset.range (2*p+1), C (ε^i) * term Y i j

def powers : Prop :=
  (∀ j : ℕ, trace 0 (X^(2*j)) = 0) ∧ trace 0 X = 0 ∧
    ∀ j : ℕ, trace 0 (X^(2*j+3)) = S j

def TraceContraction : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    ∃ d : ℕ, ∀ Y : Frame3 p,
      term Y 0 = 0 ∧ (∀ i, rowBound d (term Y i)) ∧
      (∀ σ, rowBound d (targetTrace Y σ)) ∧
      ∀ ε σ c : ℝ, bad Y ε σ c →
        (∀ j, C c * targetTrace Y σ j = traceSum Y ε j)

def SeriesRemainder : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ B : ℝ, 0 < B ∧
    ∀ Y ∈ stiefel 3 (3+p), ∀ ε : ℝ, |ε| ≤ 1 →
      rowNorm (fun j => traceSum (p := p) Y ε j - C ε * term Y 1 j -
        C (ε^2) * term Y 2 j) ≤ B * |ε|^3

end CriticalFeedback.Four
