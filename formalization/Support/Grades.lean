module

public import Support.Scalar
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Section 8. Finite functionals, nodes, grades and removal of common factors. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Reflection

def J (a : ℕ) := 40*d a + 2
def K₀ (a : ℕ) := 6*d a - 5

abbrev Moments (F : Type) (a : ℕ) := Fin (40*d a + 1) → F
abbrev Weights (a : ℕ) := Fin (J a) → ℝ

/-- Monomial coordinates on the dual of P_{40d}. -/
def applyMom {F : Type} [Field F] (a : ℕ) (M : Moments F a) (q : Polynomial F) : F :=
  ∑ i, M i * q.coeff i.val

def Positive (a : ℕ) (M : Moments ℝ a) : Prop :=
  ∀ q : RPoly, q.natDegree ≤ 10*d a → q ≠ 0 → 0 < applyMom a M (q * negArg q)

def Rule (a : ℕ) (M : Moments ℝ a) (y χ : Weights a) : Prop :=
  Function.Injective y ∧ (∀ i, 0 < y i ∧ χ i ≠ 0) ∧
    ∀ q : RPoly, q.natDegree ≤ 40*d a → applyMom a M q = ∑ i, χ i * q.eval (y i)

def nodes (a : ℕ) (y χ : Weights a) (ρ : ℝ) : Nodes (J a) :=
  ⟨fun i => (ρ * y i)⁻¹, fun i => -(ρ * y i)^(K₀ a) * χ i⟩

def MomentSpace : Prop :=
  ∀ a, 1 ≤ a →
    IsOpen {M | Positive a M} ∧ (∃ M, Positive a M) ∧
    (∀ (M : Moments ℝ a) (y : Weights a), Function.Injective y → (∀ i, 0 < y i) →
      ∃ χ, Rule a M y χ) ∧
    (∀ (M : Moments ℝ a) (y χ : Weights a), Rule a M y χ →
      ∀ ρ : ℝ, 0 < ρ → Valid a (nodes a y χ ρ))

structure Grades where
  b : ℕ
  ℓ : ℕ
  g : ℕ
  j : ℕ

namespace Grades
variable (e : Grades)

def ok (a : ℕ) : Prop :=
  2 ≤ e.b ∧ e.b + e.ℓ = d a ∧ e.j + 2*e.g = 3*e.b-6

def M (a : ℕ) := r a + 1 + e.ℓ
def s₀ := 2*e.ℓ + 2 + e.g
def p₀ (a : ℕ) := 2*L a - 2 - e.ℓ
def R := 2*e.ℓ + 2*e.g + 3
def gap := 2*e.ℓ + 2

end Grades

def IndexArithmetic : Prop :=
  ∀ (a : ℕ) (e : Grades), 1 ≤ a → e.ok a →
    2*e.s₀ + e.j = e.M a - 1 ∧
    e.R = e.s₀ + e.g + 1 ∧ e.R + e.j = e.p₀ a + 1 ∧
    e.s₀ + 1 + K₀ a = e.g + 2*e.M a ∧
    2*e.g + 4*e.ℓ + 4 < K₀ a ∧ e.g + e.M a < 10*d a ∧
    (a = 1 → e.b = 2 ∧ e.ℓ = 0 ∧ e.g = 0 ∧ e.j = 0 ∧ e.gap = 2)

def common (lam : ℝ) (P : Row) (e : Grades) (c : RPoly) (V₀ : Row) (W₀ : RPoly) : Prop :=
  c ≠ 0 ∧ c.natDegree ≤ e.g ∧ Primitive V₀ ∧ rowBound (2*e.b-2-e.g) V₀ ∧
  (∃ i, (V₀ i).natDegree + e.g = 2*e.b-2) ∧
  V lam P = (fun i => c * V₀ i) ∧
  W lam P = c * dilate lam c * W₀ ∧ W₀ ≠ 0 ∧ W₀.natDegree ≤ e.j

def CommonFactors : Prop :=
  ∀ (a : ℕ) (lam : ℝ) (l : Leading), 1 ≤ a → l.ok a → lam < 0 → lam ≠ -1 →
    ∃ (e : Grades) (c : RPoly) (V₀ : Row) (W₀ : RPoly),
      e.ok a ∧ e.b = l.b ∧ e.ℓ = l.ℓ ∧ common lam l.P e c V₀ W₀ ∧
      dot V₀ (moveRow (lam^2) l.P) = X^2 * dilate lam c * W₀ ∧
      C lam * dot (moveRow lam V₀) l.P = X^2 * c * W₀

structure Core where
  h : RPoly
  k : RPoly
  c : RPoly
  w : RPoly

namespace Core
variable (x : Core)

def ok (e : Grades) : Prop :=
  x.h.natDegree ≤ e.ℓ ∧ x.k.natDegree ≤ e.ℓ ∧
  coeffNorm x.h ^ 2 + coeffNorm x.k ^ 2 = 1 ∧
  x.c.natDegree ≤ e.g ∧ coeffNorm x.c = 1 ∧
  x.w.natDegree ≤ e.j ∧ coeffNorm x.w = 1

def D (a : ℕ) (lam : ℝ) := Dpoly a lam x.h x.k
def Y (a : ℕ) (lam : ℝ) := Ypoly a lam x.h x.k
def barD (e : Grades) (a : ℕ) (lam : ℝ) := reflect (e.M a) (x.D a lam)
def barY (e : Grades) (a : ℕ) (lam : ℝ) := reflect (e.M a - 1) (x.Y a lam)
def barC (e : Grades) := reflect e.g x.c
def barW (e : Grades) := reflect e.j x.w

def H (e : Grades) (a : ℕ) (lam : ℝ) :=
  x.barC e * x.barD e a lam * dilate lam (x.barD e a lam)

def T (e : Grades) (a : ℕ) (lam ρ : ℝ) :=
  coeffNorm (dilate ρ (x.barC e)) * coeffNorm (dilate ρ (x.barD e a lam))^2

end Core

def coreLimit (e : Grades) (x : ℕ → Core) (x₀ : Core) : Prop :=
  PolyLimit e.ℓ (fun i => (x i).h) x₀.h ∧ PolyLimit e.ℓ (fun i => (x i).k) x₀.k ∧
  PolyLimit e.g (fun i => (x i).c) x₀.c ∧ PolyLimit e.j (fun i => (x i).w) x₀.w

end CriticalFeedback.Reflection
