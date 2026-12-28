module

public import Support.Model
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Log

/-! Appendix B. Boundary certificates for a family of integer polynomials. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical

namespace CriticalFeedback.Effective

abbrev ZPoly (I : Type) := MvPolynomial I ℤ

def height {I : Type} (P : ZPoly I) : ℕ :=
  ∑ u ∈ P.support, (P.coeff u).natAbs

def yDegree {I Y : Type} [Fintype Y] (P : ZPoly (I ⊕ Y)) : ℕ :=
  P.support.sup (fun u => ∑ i : Y, u (.inr i))

def parameterDegree {I Y : Type} [Fintype I] (P : ZPoly (I ⊕ Y)) : ℕ :=
  P.support.sup (fun u => ∑ i : I, u (.inl i))

def evaluate {I : Type} (P : ZPoly I) (x : I → ℝ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) x P

def cost {I Y : Type} (P : ZPoly (I ⊕ Y)) (τ : I → ℝ) (y : Y → ℝ) : ℝ :=
  evaluate P (Sum.elim τ y)

def cube (I : Type) : Set (I → ℝ) := {τ | ∀ i, τ i ∈ Set.Icc (0:ℝ) 1}

def GoodFamily {I Y : Type} [Fintype Y] (P : ZPoly (I ⊕ Y)) : Prop :=
  (∀ τ ∈ cube I, ∀ y, 0 ≤ cost P τ y) ∧
  (∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ τ ∈ cube I, ∀ y : Y → ℝ,
    R ≤ ∑ i, (y i)^2 → B < cost P τ y)

def success {I Y : Type} (P : ZPoly (I ⊕ Y)) (τ : I → ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ IsLeast (Set.range (cost P τ)) m

def boundary {I Y : Type} (P : ZPoly (I ⊕ Y)) : Set (cube I) :=
  frontier {τ : cube I | success P τ.val}

def Q₀ (q h : ℕ) := (h-1)^q
def L₀ (q t h : ℕ) := q*(h-2)+t

def exponent (q t h b : ℕ) : ℕ :=
  let a₀ := Nat.clog 2 h
  1 + Q₀ q h * (q*a₀ + 1 + (L₀ q t h+1)*(a₀+b))

def Fits {I Y : Type} [Fintype Y] (P : ZPoly (I ⊕ Y)) (t h b : ℕ) : Prop :=
  GoodFamily P ∧ 1 ≤ t ∧ yDegree P ≤ t ∧ Even h ∧ t < h ∧ height P ≤ 2^b

/-- Lemma B.1. Arbitrary finite coordinate types, including empty lists. -/
def BoundaryCertificate : Prop :=
  ∀ (I Y : Type) [Fintype I] [Fintype Y] (P : ZPoly (I ⊕ Y)) (t h b : ℕ),
    Fits P t h b →
    let q := Fintype.card Y
    ∃ g : ZPoly I, g ≠ 0 ∧ height g < 2^(exponent q t h b) ∧
      g.totalDegree ≤ Q₀ q h * (L₀ q t h + 1) * parameterDegree P ∧
      ∀ τ ∈ boundary P, evaluate g τ.val = 0

def objective {I Y : Type} [Fintype Y] (P : ZPoly (I ⊕ Y))
    (h : ℕ) (δ : ℝ) (τ : I → ℝ) (y : Y → ℝ) : ℝ :=
  cost P τ y + δ/h * ∑ i, (y i)^h

/-- The finite monomial reduction in the proof of B.1. none denotes δ⁻¹. -/
def ReductionMatrix : Prop :=
  ∀ (I Y : Type) [Fintype I] [Fintype Y] (P : ZPoly (I ⊕ Y)) (t h b : ℕ),
    Fits P t h b →
    let q := Fintype.card Y
    let H := 2^b
    let B := h*H*(t*H)^(L₀ q t h)
    let U := Y → Fin (h-1)
    ∃ A : Matrix U U (ZPoly (Option I)),
      (∀ i, (∑ j, height (A i j)) ≤ B) ∧
      (∀ i j, (A i j).support.sup (fun m => ∑ z : I, m (some z)) ≤
        (L₀ q t h + 1) * parameterDegree P) ∧
      (Q₀ q h).factorial * (1+B)^(Q₀ q h) < 2^(exponent q t h b) ∧
      ∀ τ ∈ cube I, ∀ δ : ℝ, 0 < δ →
        let F := objective P h δ τ
        (∃ y, IsLeast (Set.range F) (F y)) ∧
        ∀ y, IsLeast (Set.range F) (F y) →
          let v := fun u : U => ∏ i, (y i)^(u i).val
          let M := A.map (fun f => evaluate f (fun j => Option.elim j δ⁻¹ τ))
          v ≠ 0 ∧ M.mulVec v = (h * F y) • v

def dyadic (e : ℕ) : ℝ := ((2 : ℝ)^e)⁻¹
def layer (e i : ℕ) : ℝ := dyadic ((8*e)^i)
def layers (e k : ℕ) : Fin k → ℝ := fun i => layer e (i.val+1)

def nested {k : ℕ} (e : ℕ) (τ : Fin k → ℝ) : Prop :=
  (∀ i, 0 < τ i ∧ (i.val = 0 → τ i < dyadic (3*e))) ∧
  ∀ i j, j.val = i.val+1 → τ j < (τ i)^(4*e)

def SingleChoice : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : ZPoly (Fin 1 ⊕ Y)) (q t h b : ℕ),
    Fits P t h b → Fintype.card Y ≤ q →
    (∀ᶠ τ in 𝓝[>] (0 : ℝ), success P (fun _ => τ)) →
    success P (fun _ => dyadic (exponent q t h b))

def NestedChoice : Prop :=
  ∀ (k : ℕ) (Y : Type) [Fintype Y] (P : ZPoly (Fin k ⊕ Y))
    (F₀ : ZPoly (Fin k)) (q t h b : ℕ),
    1 ≤ k → Fits P t h b → Fintype.card Y ≤ q → parameterDegree P ≤ b →
    let e := exponent q t h b
    F₀ ≠ 0 → F₀.totalDegree ≤ e → height F₀ ≤ 2^e →
    nested e (layers e k) ∧
    (∀ τ, nested (k := k) e τ → evaluate F₀ τ ≠ 0) ∧
    ((∃ τ, nested e τ ∧ success P τ) → ∀ τ, nested e τ → success P τ)

end CriticalFeedback.Effective
