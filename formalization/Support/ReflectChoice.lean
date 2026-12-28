module

public import Support.Separation
public import Support.Explicit

/-! Appendix B, the reflected pair. The polynomial extensions are specified
off the common denominator locus. The final choice also tests invertibility. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Effective
open Reflection

def grid (a : ℕ) (i : Fin (J a)) : ℝ := i.val + 1

def initialWeight (a : ℕ) (i : Fin (J a)) : ℝ :=
  (-1 : ℝ)^(J a - (i.val+1)) * (Nat.choose (J a-1) i.val : ℝ) *
    ∑ h : Fin (J a), 2 * (∏ k ∈ Finset.univ.erase i,
      (Complex.I * grid a h - grid a k)).re

def InitialWeights : Prop :=
  ∀ a, 1 ≤ a →
    (∀ i, (∃ z : ℤ, initialWeight a i = z) ∧ |initialWeight a i| < (2:ℝ)^(J a ^ 2)) ∧
    (∀ q : RPoly, q.natDegree ≤ J a - 1 →
      (∑ i, initialWeight a i * q.eval (grid a i)) =
        ((J a - 1).factorial : ℝ) * ∑ i, 2 * (atC q (Complex.I * grid a i)).re) ∧
    Positive a (fun k => ∑ i, initialWeight a i * (grid a i)^k.val)

abbrev ReflectParam (a : ℕ) := Fin (J a+3)
abbrev ReflectVars (a : ℕ) := Entries (N a) 3
abbrev Samples (a : ℕ) := Fin (n a+1)

def sample (a : ℕ) (i : Samples a) : ℝ := i.val + 1

def reflectExponent (a : ℕ) := exponent (3*N a) 6 8 (J a ^ 13)

def weights (a : ℕ) (τ : ReflectParam a → ℝ) : Weights a :=
  fun i => initialWeight a i + τ (Fin.castAdd 3 i)

def rho (a : ℕ) (τ : ReflectParam a → ℝ) : ℝ := τ (Fin.natAdd (J a) (0 : Fin 3))
def lambdaR (a : ℕ) (τ : ReflectParam a → ℝ) : ℝ := -1 + τ (Fin.natAdd (J a) (1 : Fin 3))
def scaleS (a : ℕ) (τ : ReflectParam a → ℝ) : ℝ := τ (Fin.natAdd (J a) (2 : Fin 3))
def poleData (a : ℕ) (τ : ReflectParam a → ℝ) :=
  nodes a (grid a) (weights a τ) (rho a τ)

def Γ (a : ℕ) (τ : ReflectParam a → ℝ) : ℝ :=
  let ρ := rho a τ
  let lam := lambdaR a τ
  ((J a).factorial : ℝ)^(4*J a) * (ρ*lam)^(4*J a) *
    (∏ i, ∏ j, (lam * grid a j - grid a i)) *
    ∏ v : Samples a, ∏ j : Fin (J a),
      ((sample a v * ρ * grid a j - 1) * (lam * sample a v * ρ * grid a j - 1))

def blockC (a : ℕ) (D : Nodes (J a)) (lam s v : ℝ) : Mat ℝ 3 (J a) :=
  Matrix.of fun i j =>
    let u := perp a (D.z j / lam)
    s * D.ξ j * ![u 0 / (v-D.z j), u 1 / (v-D.z j),
      (∑ k, omega a v k * u k) / (v*(lam*v - D.z j))] i

def blockD (a : ℕ) (Y : Three a) (lam v : ℝ) : Mat ℝ 3 3 :=
  Matrix.of fun i j =>
    ![(F a Y j).eval v, (G a Y j).eval v,
      ((A a).eval v * (F a Y j).eval (lam*v) +
       (B a).eval v * (G a Y j).eval (lam*v)) / v] i

def systemAt (a : ℕ) (τ : ReflectParam a → ℝ) :=
  system a (poleData a τ) (lambdaR a τ) (scaleS a τ)

def matrixAt (a : ℕ) (τ : ReflectParam a → ℝ) :=
  matrix a (poleData a τ) (lambdaR a τ) (scaleS a τ)

def rawPhi (a : ℕ) (τ : ReflectParam a → ℝ) (Y : Three a) (v : Samples a) : ℝ :=
  let lam := lambdaR a τ
  let s := scaleS a τ
  let D := poleData a τ
  (Γ a τ • Matrix.fromBlocks (systemAt a τ) (rhs a D lam * Y)
    (blockC a D lam s (sample a v)) (blockD a Y lam (sample a v))).det

def rawF₀ (a : ℕ) (τ : ReflectParam a → ℝ) : ℝ :=
  Γ a τ * (Γ a τ • systemAt a τ).det

def SchurSamples : Prop :=
  ∀ (a : ℕ) (τ : ReflectParam a → ℝ) (Y : Three a) (i : Samples a),
    1 ≤ a → rawF₀ a τ ≠ 0 →
      let lam := lambdaR a τ
      let s := scaleS a τ
      let D := poleData a τ
      let v := sample a i
      (systemAt a τ).det ≠ 0 ∧ Γ a τ ≠ 0 ∧
      (matrixAt a τ * Y.map scalar).map (fun f => value f v) =
        blockD a Y lam v - blockC a D lam s v * (systemAt a τ)⁻¹ * (rhs a D lam * Y) ∧
      rawPhi a τ Y i =
        Γ a τ ^ (J a+3) * (systemAt a τ).det * value (ratDet (matrixAt a τ) Y) v

def certificate (a : ℕ) (P : ZPoly (ReflectParam a ⊕ ReflectVars a))
    (F₀ : ZPoly (ReflectParam a))
    (Φ : Samples a → ZPoly (ReflectParam a ⊕ ReflectVars a)) : Prop :=
  F₀ ≠ 0 ∧ F₀.totalDegree ≤ J a ^ 7 ∧ height F₀ ≤ 2^(J a ^ 7) ∧
  (∀ i, (Φ i).totalDegree ≤ J a ^ 7 ∧ height (Φ i) ≤ 2^(J a ^ 7)) ∧
  (∀ τ, evaluate F₀ τ = rawF₀ a τ) ∧
  (∀ τ y i, Γ a τ ≠ 0 → cost (Φ i) τ y = rawPhi a τ (frameOf y) i) ∧
  (∀ τ y, cost P τ y = defect (frameOf y) +
    ∑ i : Samples a, (cost (Φ i) τ y - cost (Φ 0) τ y)^2) ∧
  Fits P 6 8 (J a ^ 13) ∧ parameterDegree P ≤ J a ^ 13 ∧
  (∀ τ, evaluate F₀ τ ≠ 0 → (success P τ ↔ nonconstantDet (matrixAt a τ)))

def ReflectedCost : Prop :=
  ∀ a, 1 ≤ a →
    (∃ P F₀ Φ, certificate a P F₀ Φ) ∧
    ∀ P F₀ Φ, certificate a P F₀ Φ →
      ∀ b : ℕ, 1 ≤ b →
        ∃ τ, nested b τ ∧ evaluate F₀ τ ≠ 0 ∧ success P τ

def ReflectChoice : Prop :=
  ∀ a, 1 ≤ a →
    let τ := layers (reflectExponent a) (J a+3)
    rawF₀ a τ ≠ 0 ∧ (systemAt a τ).det ≠ 0 ∧ rationalTest (matrixAt a τ)

end CriticalFeedback.Effective
