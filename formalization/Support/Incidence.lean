module

public import Support.Splitting

/-! Theorem 4.1. Coefficient realification and the real incidence projection. -/
@[expose] public section
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback.Geometry

abbrev ambient (a b : ℕ) := 2*a+2*b

def splitIndex (a b : ℕ) : Fin (ambient a b) ≃ Fin (a+b + (a+b)) :=
  finCongr ((Nat.mul_add 2 a b).symm.trans (Nat.two_mul (a+b)))

def realify {a b : ℕ} (Z : Mat CPoly a (a+b)) : Mat RPoly (2*a) (ambient a b) :=
  let R := Z.map (part Complex.re)
  let J := Z.map (part Complex.im)
  (stack (beside R (-J)) (beside J R)).submatrix
    (finCongr (Nat.two_mul a)) (splitIndex a b)

def realVector {a b : ℕ} (v : Fin (a+b) → ℂ) (i : Fin (ambient a b)) : ℝ :=
  Sum.elim (Complex.re ∘ v) (Complex.im ∘ v) (finSumFinEquiv.symm (splitIndex a b i))

def directions {a b k : ℕ} (W : Mat ℂ (a+b) k) : Mat ℝ (ambient a b) k :=
  Matrix.of fun i j => realVector (a := a) (b := b) (fun h => W h j) i

def realTest {a b : ℕ} (Z : Mat CPoly a (a+b)) (Y : BasisMat ℝ (2*a) (2*b)) : Prop :=
  ∃ c : ℝ, planeDet (realify Z) Y = C c * X ^ ((2*a)*(2*b))

/-- The complex part has complex dimension j. The remaining 2q real
basis vectors lift to vectors independent over ℂ modulo that part. -/
def Adapted {a b j q : ℕ} (Y : BasisMat ℝ (2*a) (2*b))
    (U : Mat ℂ (a+b) j) (W : Mat ℂ (a+b) (2*q)) : Prop :=
  j+q = a ∧ Frame Y ∧ Frame (beside U W) ∧
  (∀ v, v ∈ spanCols U ↔
    realVector (a := a) (b := b) v ∈ spanCols Y ∧
    realVector (a := a) (b := b) (Complex.I • v) ∈ spanCols Y) ∧
  spanCols Y = spanCols (beside
    (beside (directions (a := a) (b := b) U) (directions (a := a) (b := b) (Complex.I • U)))
    (directions (a := a) (b := b) W))

def Decompose : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ Y : BasisMat ℝ (2*a) (2*b), Frame Y →
    ∃ (j q : ℕ) (U : Mat ℂ (a+b) j) (W : Mat ℂ (a+b) (2*q)), Adapted Y U W

/-- Arbitrary column assignment on the independent directions.
Degree grades are imposed on Z as well as on A and T. -/
def AssignColumns : Prop :=
  ∀ (a b j q : ℕ) (Y : BasisMat ℝ (2*a) (2*b))
    (U : Mat ℂ (a+b) j) (W : Mat ℂ (a+b) (2*q)),
    Adapted Y U W → ∀ (A : Mat CPoly a j) (T : Mat CPoly a (2*q)),
      entriesLE (2*b) A → entriesLE (2*b) T →
      ∃ Z : Mat CPoly a (a+b), entriesLE (2*b) Z ∧ Z * U.map C = A ∧ Z * W.map C = T

def Factorization : Prop :=
  ∀ (a b j q : ℕ) (Y : BasisMat ℝ (2*a) (2*b))
    (U : Mat ℂ (a+b) j) (W : Mat ℂ (a+b) (2*q)),
    0 < a → 0 < b → Adapted Y U W →
    ∀ Z : Mat CPoly a (a+b), entriesLE (2*b) Z → ¬ BadComplex Z →
      (q = 0 → ¬ realTest Z Y) ∧
      (0 < q →
        ∀ (s : Fin j → ℕ) (f : Fin q → ℕ) (B : Mat CPoly a j)
          (P : Mat CPoly q a) (D : Mat CPoly j j),
        Saturates s (fun _ => 2*b) f (Z * U.map C) B P D →
        let R := realStack (P * (Z * W.map C))
        D.det ≠ 0 ∧ Sections (doubleGrade f) R ∧
        (∃ c : ℂ, c ≠ 0 ∧ (planeDet (realify Z) Y).map Complex.ofRealHom =
          C c * D.det * conjugate D.det * R.det.map Complex.ofRealHom) ∧
        (realTest Z Y → R.det = 0 ∨
          ∃ c : ℝ, c ≠ 0 ∧ R.det = C c * X ^ (2 * ∑ i, f i)))

abbrev Params (a b : ℕ) := Bool × Coord (fun _ : Fin a => 2*b) (a+b)

def parameters {a b : ℕ} (Z : Mat CPoly a (a+b)) : Params a b → ℝ :=
  realCoords (coeffs (fun _ => 2*b) Z)

def family (a b : ℕ) (P : Mat CPoly a (a+b) → Prop) : Set (Params a b → ℝ) :=
  {x | ∃ Z : Mat CPoly a (a+b), entriesLE (2*b) Z ∧ P Z ∧ x = parameters Z}

def PlaneCost : Prop :=
  ∀ (a b j q : ℕ) (Y : BasisMat ℝ (2*a) (2*b))
    (U : Mat ℂ (a+b) j) (W : Mat ℂ (a+b) (2*q)),
    0 < a → 0 < b → Adapted Y U W → 0 < q →
    (∀ (t : ℕ) (f : Fin q → ℕ),
      RealCodim (family a b (fun Z =>
        ¬ BadComplex Z ∧ SplitType (2*b) t f (Z * U.map C) ∧
        realTest Z Y ∧ planeDet (realify Z) Y ≠ 0)) (costNonzero a q (2*b) t (excess f)) ∧
      RealCodim (family a b (fun Z =>
        ¬ BadComplex Z ∧ SplitType (2*b) t f (Z * U.map C) ∧
        planeDet (realify Z) Y = 0)) (costZero a q (2*b) t)) ∧
    RealCodim (family a b (fun Z => ¬ BadComplex Z ∧ realTest Z Y)) (4*a*b)

abbrev ProjCoord (a b : ℕ) := Fin (ambient a b) × Fin (ambient a b)

def projCoords {a b : ℕ} (Q : Mat ℝ (ambient a b) (ambient a b)) : ProjCoord a b → ℝ :=
  Function.uncurry Q

def nonComplex {a b : ℕ} (Q : Mat ℝ (ambient a b) (ambient a b)) : Prop :=
  ∃ v : Fin (a+b) → ℂ, realVector (a := a) (b := b) v ∈ spanCols Q ∧
    realVector (a := a) (b := b) (Complex.I • v) ∉ spanCols Q

def badFibre {a b : ℕ} (Z : Mat CPoly a (a+b)) : Set (ProjCoord a b → ℝ) :=
  {x | ∃ Q ∈ projectors (2*a) (ambient a b),
    x = projCoords Q ∧ nonComplex Q ∧
      ∃ Y : BasisMat ℝ (2*a) (2*b), Frame Y ∧ spanCols Y = spanCols Q ∧ realTest Z Y}

def rotate (a b : ℕ) (u v : ℝ) : Mat ℝ (ambient a b) (ambient a b) :=
  let U : Mat ℝ (a+b) (a+b) := u • 1
  let V : Mat ℝ (a+b) (a+b) := v • 1
  (stack (beside U (-V)) (beside V U)).submatrix (splitIndex a b) (splitIndex a b)

def orbit {a b : ℕ} (Q : Mat ℝ (ambient a b) (ambient a b)) :
    Set (ProjCoord a b → ℝ) :=
  {x | ∃ u v : ℝ, u^2 + v^2 = 1 ∧
    x = projCoords (rotate a b u v * Q * (rotate a b u v)ᵀ)}

def RotationFibre : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∀ Z : Mat CPoly a (a+b), entriesLE (2*b) Z →
      (∀ Q ∈ projectors (2*a) (ambient a b), projCoords Q ∈ badFibre Z →
        orbit Q ⊆ badFibre Z ∧ DimLE (orbit Q) 1 ∧ DimGE (orbit Q) 1) ∧
      ((badFibre Z).Nonempty → DimGE (badFibre Z) 1)

def incidence (a b : ℕ) : Set ((Params a b ⊕ ProjCoord a b) → ℝ) :=
  {w | ∃ Z : Mat CPoly a (a+b), entriesLE (2*b) Z ∧ ¬ BadComplex Z ∧
    ∃ x ∈ badFibre Z, w = pairCoords (parameters Z) x}

def IncidenceProjection : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    let G := projCoords '' projectors (2*a) (ambient a b)
    DimLE G (4*a*b) ∧ DimGE G (4*a*b) ∧
    Semialgebraic (incidence a b) ∧ DimLE (incidence a b) (Fintype.card (Params a b)) ∧
    Smaller (family a b BadComplex) ∧
    Smaller (family a b (fun Z => ¬ BadComplex Z ∧ (badFibre Z).Nonempty))

/-- Theorem 4.1 in the full coefficient space, and its use for existence. -/
def Realification : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    Smaller (family a b (fun Z => ¬ Excludes (realify Z))) ∧
    ∃ Z : Mat CPoly a (a+b), entriesLE (2*b) Z ∧ Excludes (realify Z)


/-- The entirely complex plane case without a residual quotient. -/
def ComplexPlaneProduct : Prop :=
  ∀ (a b : ℕ) (Y : BasisMat ℝ (2*a) (2*b)) (U : BasisMat ℂ a b),
    0 < a → 0 < b → Frame Y → Frame U →
    spanCols Y = spanCols (beside (directions (a := a) (b := b) U)
      (directions (a := a) (b := b) (Complex.I • U))) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ Z : Mat CPoly a (a+b),
        (planeDet (realify Z) Y).map Complex.ofRealHom =
          C (c : ℂ) * planeDet Z U * conjugate (planeDet Z U)

end CriticalFeedback.Geometry
