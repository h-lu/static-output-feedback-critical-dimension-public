module

public import Support.Reflection
public import Mathlib.Analysis.Analytic.Basic

/-! Construction 7.3 with the explicit node system of Appendix B. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Reflection

abbrev RRow := Fin 3 → RF

def scalar (c : ℝ) : RF := algebraMap ℝ RF c
def tRF : RF := embed X
def value (f : RF) (x : ℝ) : ℝ := RatFunc.eval (RingHom.id ℝ) x f
def stretch (t : ℝ) (f : RF) : RF := embed (dilate t f.num) / embed (dilate t f.denom)

structure Nodes (J : ℕ) where
  z : Fin J → ℝ
  ξ : Fin J → ℝ

def Valid {J : ℕ} (a : ℕ) (D : Nodes J) : Prop :=
  8*d a ≤ J ∧ Function.Injective D.z ∧ ∀ i, 0 < D.z i ∧ D.ξ i ≠ 0

def omega (a : ℕ) (v : ℝ) : Fin 2 → ℝ := ![(A a).eval v, (B a).eval v]
def perp (a : ℕ) (v : ℝ) : Fin 2 → ℝ := ![(B a).eval v, -(A a).eval v]

def basis (a : ℕ) (k : Fin 2) (l : Fin (N a)) : RPoly :=
  ![topBasis a l, bottomBasis a l] k

def system {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) : Mat ℝ J J :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    s * D.ξ j * (∑ k, omega a (D.z i) k * perp a (D.z j / lam) k) /
      (lam * D.z i - D.z j)

def rhs {J : ℕ} (a : ℕ) (D : Nodes J) (lam : ℝ) : Mat ℝ J (N a) :=
  Matrix.of fun i l => ∑ k, omega a (D.z i) k * (basis a k l).eval (lam * D.z i)

def ell {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) : Mat ℝ J (N a) :=
  (system a D lam s)⁻¹ * rhs a D lam

def deformed {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) : Mat RF 2 (N a) :=
  Matrix.of fun k l => embed (basis a k l) -
    ∑ i, scalar (s * D.ξ i * perp a (D.z i / lam) k * ell a D lam s i l) /
      (tRF - scalar (D.z i))

/-- Equation (7.5), independently of the closed formula for its solution. -/
def satisfies {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) (P : Mat RF 2 (N a)) : Prop :=
  (∀ i k l, ((P k l).denom.eval (lam * D.z i)) ≠ 0) ∧
  ∀ k l, P k l = embed (basis a k l) -
    ∑ i, scalar (s * D.ξ i * perp a (D.z i / lam) k *
      (∑ b, omega a (D.z i) b * value (P b l) (lam * D.z i))) / (tRF - scalar (D.z i))

def matrix {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) : Mat RF 3 (N a) :=
  let P := deformed a D lam s
  Matrix.of fun i l => ![P 0 l, P 1 l,
    (embed (A a)*stretch lam (P 0 l) + embed (B a)*stretch lam (P 1 l)) / tRF] i

def NodeSystem : Prop :=
  ∀ (a J : ℕ) (D : Nodes J) (lam : ℝ), 1 ≤ a → Valid a D → lam < 0 →
    system a D lam 0 = 1 ∧
    (∀ i l, AnalyticAt ℝ (fun s => ell a D lam s i l) 0) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), (system a D lam s).det ≠ 0) ∧
    ∀ s : ℝ, (system a D lam s).det ≠ 0 →
      system a D lam s * ell a D lam s = rhs a D lam ∧
      (∀ P, satisfies a D lam s P ↔ P = deformed a D lam s) ∧
      ∀ i l, ell a D lam s i l =
        ∑ k, omega a (D.z i) k * value (deformed a D lam s k l) (lam * D.z i)

def rowsOn {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) (Y : Three a) : Mat RF 2 3 :=
  deformed a D lam s * Y.map scalar

def normal (R : Mat RF 2 3) : RRow := cross (R 0) (R 1)

def response (lam : ℝ) (R : Mat RF 2 3) (i : Fin 2) : RF :=
  dot (stretch lam ∘ R i) (normal R) / tRF

def nodeProduct {J : ℕ} (D : Nodes J) : RPoly := ∏ i, (X - C (D.z i))

def bothProduct {J : ℕ} (D : Nodes J) (lam : ℝ) : RPoly :=
  nodeProduct D * ∏ i, (X - C (D.z i / lam))

def clears (b : RPoly) (grade : ℕ) (f : RF) : Prop :=
  ∃ h : RPoly, embed b * f = embed h ∧ h.natDegree ≤ grade

/-- The response has no pole at zero. Clearing the two simple pole lists
gives the prescribed infinity bound. The final determinant is polynomial. -/
def PolynomialMinors : Prop :=
  ∀ (a J : ℕ) (D : Nodes J) (lam s : ℝ), 1 ≤ a → Valid a D → lam < 0 →
    (system a D lam s).det ≠ 0 →
    rationalMinors (n a) (matrix a D lam s) ∧
      ∀ Y : Three a,
        let R := rowsOn a D lam s Y
        let y := response lam R
        (∀ j, clears (nodeProduct D) (J+2*d a) (normal R j)) ∧
        (∀ i, clears (bothProduct D lam) (2*J+r a) (y i)) ∧
        ratDet (matrix a D lam s) Y = embed (A a)*y 0 + embed (B a)*y 1 ∧
        ∃ f : RPoly, f.natDegree ≤ n a ∧ ratDet (matrix a D lam s) Y = embed f

end CriticalFeedback.Reflection
