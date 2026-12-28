module

public import Support.Dyadic

/-! # The finite coefficient matrix (A.9) and its normal equations -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Box

abbrev Order (m p : ℕ) := Equiv.Perm (Fin (m+p))

def left {m p : ℕ} (σ : Order m p) (i : Fin m) := σ (Fin.castAdd p i)
def right {m p : ℕ} (σ : Order m p) (j : Fin p) := σ (Fin.natAdd m j)

def lam {m p : ℕ} (V : Mat RF m (m+p)) (k : ℤ) (σ : Order m p) :=
  asPolynomial (Bridge.t^k * minor V (left σ))

def pivotOK {m p : ℕ} (V : Mat RF m (m+p)) (k : ℤ) (σ : Order m p) : Prop :=
  StrictMono (left σ) ∧ StrictMono (right σ) ∧ (lam V k σ).coeff 0 ≠ 0

def rawZ {m p : ℕ} (V : Mat RF m (m+p)) (k : ℤ) (σ : Order m p) :=
  embed (lam V k σ) • ((V.submatrix id (left σ))⁻¹ * V.submatrix id (right σ))

def Z {m p : ℕ} (V : Mat RF m (m+p)) (k : ℤ) (σ : Order m p) :=
  (rawZ V k σ).map asPolynomial

def PivotExistence : Prop :=
  ∀ (m p : ℕ) (V : Mat RF m (m+p)) (k : ℤ), 0 < m → 0 < p →
    Bridge.Missing k V →
    (∃ σ, pivotOK V k σ) ∧
    ∀ σ, pivotOK V k σ →
      (V.submatrix id (left σ)).det ≠ 0 ∧
      embed (lam V k σ) = Bridge.t^k * minor V (left σ) ∧
      (lam V k σ).natDegree ≤ m*p ∧ entriesLE (m*p) (Z V k σ) ∧
      (Z V k σ).map embed = rawZ V k σ ∧
      (rationalRows V → ratPoly (lam V k σ) ∧ ratMatrix (Z V k σ))

abbrev Col (m p : ℕ) := Fin (m+p) × Fin (p+1)
abbrev Row (m p : ℕ) := Fin m ⊕ (Fin p × Fin (m*p+p+1))

def dRow {m p : ℕ} (x : Col m p → ℝ) (i : Fin m) :=
  Effective.polyOf (fun j : Fin (p+1) => x (Fin.castAdd p i,j))

def yRow {m p : ℕ} (x : Col m p → ℝ) (i : Fin p) :=
  Effective.polyOf (fun j : Fin (p+1) => x (Fin.natAdd m i,j))

def output {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) (x : Col m p → ℝ) : Row m p → ℝ
  | .inl i => (dRow x i).coeff 0
  | .inr (i,j) => (vecMul (dRow x) G i - f * yRow x i).coeff j.val

def H {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) : Matrix (Row m p) (Col m p) ℝ :=
  Matrix.of fun i j => output f G (Pi.single j 1) i

def rhs (m p : ℕ) : Matrix (Row m p) (Fin m) ℝ :=
  Matrix.of fun i j => if i = .inl j then 1 else 0

def answer {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) :=
  let A := H f G
  (Aᵀ * A)⁻¹ * Aᵀ * rhs m p

def D {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) : Mat RPoly m m :=
  Matrix.of fun i j => dRow (fun k => answer f G k i) j

def Y {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) : Mat RPoly m p :=
  Matrix.of fun i j => yRow (fun k => answer f G k i) j

def W {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) :=
  (beside (D f G) (Y f G - D f G * (atPoint (Y f G) 0).map C)).map (reflect p)

def LinearSystem : Prop :=
  ∀ (m p : ℕ) (V : Mat RF m (m+p)) (k : ℤ), 0 < m → 0 < p →
    Bridge.Missing k V → ∀ σ, pivotOK V k σ →
    let f := lam V k σ
    let G := Z V k σ
    let A := H f G
    (∀ x, A.mulVec x = output f G x) ∧ Function.Injective A.mulVec ∧
    (Aᵀ * A).det ≠ 0 ∧ A * answer f G = rhs m p ∧
    atPoint (D f G) 0 = 1 ∧ D f G * G = f • Y f G ∧
    Normalized (W f G) ∧
    (∀ X₀ : BasisMat ℝ m p, Frame X₀ →
      0 < (extended (realization (W f G)) X₀).natDegree) ∧
    (rationalRows V → ratMatrix (W f G))

def log₂ (n : ℕ) := Nat.clog 2 n
def r (m p : ℕ) := m + p*(m*p+p+1)
def w (m p : ℕ) := (m+p)*(p+1)
def C₁ (m p C₀ : ℕ) := w m p * (2*C₀ + log₂ (r m p) + log₂ (w m p))
def C₂ (m p C₀ : ℕ) := 2*C₁ m p C₀ + log₂ (m+1)
def C₃ (m p C₀ : ℕ) :=
  1 + (m*p+m)*(C₂ m p C₀ + log₂ (2*p+3) + log₂ (m*p+m))

def boundedInt (a b : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℤ, (a:ℝ)*x = z ∧ z.natAbs ≤ 2^b

def clears {m p : ℕ} (f : RPoly) (G : Mat RPoly m p) (a C₀ : ℕ) : Prop :=
  0 < a ∧ (∀ i j, boundedInt a C₀ (H f G i j)) ∧ (∀ i j, boundedInt a C₀ (rhs m p i j))

def sizeBound {m p : ℕ} (a b : ℕ) (S : Plant m p) : Prop :=
  (∀ i j, boundedInt a b (S.1 i j)) ∧ (∀ i j, boundedInt a b (S.2.1 i j)) ∧
  (∀ i j, boundedInt a b (S.2.2 i j))

def Heights : Prop :=
  ∀ (m p : ℕ) (V : Mat RF m (m+p)) (k : ℤ), 0 < m → 0 < p →
    rationalRows V → Bridge.Missing k V → ∀ σ, pivotOK V k σ →
    let f := lam V k σ
    let G := Z V k σ
    Fintype.card (Row m p) = r m p ∧ Fintype.card (Col m p) = w m p ∧
    (∃ a C₀, clears f G a C₀) ∧
    ∀ a C₀, clears f G a C₀ →
      ∃ d : ℕ, 0 < d ∧ d ≤ 2^(C₁ m p C₀) ∧
        (∀ i j, boundedInt d (C₁ m p C₀) (answer f G i j)) ∧
        sizeBound (d^2) (C₂ m p C₀) (realization (W f G))

def ExplicitSystem : Prop :=
  ∀ d : Dilation.Size, d.allowed →
    let V := Dilation.Dyadic.V d (Dilation.Dyadic.τstar d)
    let k := ((d.L-d.a : ℕ) : ℤ)
    let b := Dilation.Dyadic.bits d
    let r₃ := (8*Dilation.Dyadic.expBound d)^3
    ∃ σ, pivotOK V k σ ∧ left σ = Dilation.Dyadic.pivot d ∧
      clears (lam V k σ) (Z V k σ) (2^(b*r₃)) (b*(r₃+1))

end CriticalFeedback.Box
