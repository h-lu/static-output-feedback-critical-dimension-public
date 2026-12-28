module

public import Support.TwoChoice
public import Support.Four
public import Support.Incidence

/-! Appendix B. Explicit four-point and even-channel parameters. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Effective

abbrev Entries (n m : ℕ) := Fin n × Fin m

def frameOf {n m : ℕ} (y : Entries n m → ℝ) : Mat ℝ n m :=
  Matrix.of fun i j => y (i,j)

def defect {n m : ℕ} (Y : Mat ℝ n m) : ℝ := sizeSq (Yᵀ * Y - 1)

def fourHeight (p : ℕ) :=
  let N := p+3
  let e := if p%4 = 2 then 3*p else 0
  9*(N+1)^2 + (2^e * N^3 * ∏ j ∈ Finset.range p, (12+32*j))^2

def fourExponent (p : ℕ) := exponent (3*(p+3)) 6 8 (Nat.clog 2 (fourHeight p))
def eps (p : ℕ) (τ : ℝ) := if p%4 = 2 then τ^2 else τ

def fourCost (p : ℕ) (τ : ℝ) (y : Entries (3+p) 3 → ℝ) : ℝ :=
  let Y := frameOf y
  let D := complementaryDet (m := 3) (p := p) Y (Four.K p (eps p τ))
  defect Y + sumSq (3*p) (D.comp (X + C (Four.shift p τ)))

def FourChoice : Prop :=
  ∀ a p : ℕ, Four.first a p ∨ Four.second a p →
    (∃ P : ZPoly (Fin 1 ⊕ Entries (3+p) 3),
      (∀ τ y, cost P τ y = fourCost p (τ 0) y) ∧
      height P ≤ fourHeight p ∧ Fits P 6 8 (Nat.clog 2 (fourHeight p)) ∧
      (∀ᶠ τ in 𝓝[>] (0:ℝ), success P (fun _ => τ)) ∧
      (∀ τ, success P (fun _ => τ) ↔
        ComplementTest (Four.K p (eps p τ)) (Four.shift p τ))) ∧
    let τ := dyadic (fourExponent p)
    ComplementTest (Four.K p (eps p τ)) (Four.shift p τ)

def evenHeight (m p : ℕ) :=
  let N := m+p
  m^2*(N+1)^2 + (m.factorial * (N*(p+1))^m)^2

def evenB (m p : ℕ) := 2*m + Nat.clog 2 (evenHeight m p)
def evenExponent (m p : ℕ) := exponent (m*(m+p)) (2*m) (2*m+2) (evenB m p)

abbrev paramCount (a b : ℕ) := Fintype.card (Geometry.Params a b)
abbrev Ordering (a b : ℕ) := Geometry.Params a b ≃ Fin (paramCount a b)

def complexInput (a b : ℕ) (ord : Ordering a b) (τ : Fin (paramCount a b) → ℝ) :
    Mat CPoly a (a+b) :=
  Matrix.of fun i j =>
    ∑ k : Fin (2*b+1), monomial k.val
      (Complex.ofReal (τ (ord (false,⟨i,k,j⟩))) +
        Complex.I * Complex.ofReal (τ (ord (true,⟨i,k,j⟩))))

def evenCost (a b : ℕ) (ord : Ordering a b) (τ : Fin (paramCount a b) → ℝ)
    (y : Entries (2*a+2*b) (2*a) → ℝ) : ℝ :=
  let Z := complexInput a b ord τ
  let Y := frameOf y
  defect Y + sumSq ((2*a)*(2*b)) (planeDet (Geometry.realify Z) Y)

def EvenChoice : Prop :=
  ∀ (a b : ℕ) (ord : Ordering a b), 1 ≤ a → 1 ≤ b →
    let m := 2*a
    let p := 2*b
    let k := paramCount a b
    let E := evenExponent m p
    (∃ P : ZPoly (Fin k ⊕ Entries (m+p) m),
      (∀ τ y, cost P τ y = evenCost a b ord τ y) ∧
      height P ≤ evenHeight m p ∧ parameterDegree P ≤ 2*m ∧
      Fits P (2*m) (2*m+2) (evenB m p) ∧
      (∀ τ, success P τ ↔ Excludes (Geometry.realify (complexInput a b ord τ))) ∧
      ∃ τ, nested E τ ∧ success P τ) ∧
    Excludes (Geometry.realify (complexInput a b ord (layers E k)))

end CriticalFeedback.Effective
