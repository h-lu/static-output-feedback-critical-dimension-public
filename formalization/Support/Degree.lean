module

public import Support.Transfer
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Set.Card

/-! Appendix A. Generic linear sections count subspaces, with no basis multiplicity. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical

namespace CriticalFeedback.Degree

abbrev Pivot (m N : ℕ) := {I : Fin m → Fin N // StrictMono I}

def weight {m N : ℕ} (I : Pivot m N) : ℕ :=
  ∑ h, ((I.val h).val - h.val)

def Below {m N : ℕ} (I J : Pivot m N) : Prop := ∀ h, I.val h ≤ J.val h

def Precedes {m N : ℕ} (J I : Pivot m N) : Prop :=
  Below J I ∧ weight J + 1 = weight I

def plucker {F : Type} [Field F] {m N : ℕ} (Y : Mat F N m) (I : Pivot m N) : F :=
  (Y.submatrix I.val id).det

/-- The largest nonzero pivot set in the componentwise order. -/
def Pivots {m N : ℕ} (Y : Mat ℂ N m) (I : Pivot m N) : Prop :=
  plucker Y I ≠ 0 ∧ ∀ J, plucker Y J ≠ 0 → Below J I

def InSchubert {m N : ℕ} (Y : Mat ℂ N m) (I : Pivot m N) : Prop :=
  Frame Y ∧ ∀ J, plucker Y J ≠ 0 → Below J I

def Free {m N : ℕ} (I J : Pivot m N) :=
  {ih : Fin N × Fin m // ih.1 ∉ Set.range J.val ∧ ih.1 ≤ I.val ih.2}

instance {m N : ℕ} (I J : Pivot m N) : Fintype (Free I J) :=
  inferInstanceAs (Fintype {ih : Fin N × Fin m //
    ih.1 ∉ Set.range J.val ∧ ih.1 ≤ I.val ih.2})

def chart {m N : ℕ} (I J : Pivot m N) (x : Free I J → ℂ) : Mat ℂ N m :=
  Matrix.of fun i h =>
    if i = J.val h then 1
    else if hi : i ∉ Set.range J.val ∧ i ≤ I.val h then x ⟨(i,h), hi⟩ else 0

def SchubertCharts : Prop :=
  ∀ m N : ℕ, 0 < m → m ≤ N →
    (∀ Y : Mat ℂ N m, Frame Y → ∃! I, Pivots Y I) ∧
    ∀ I : Pivot m N,
      Fintype.card (Free I I) = weight I ∧
      (∀ Y : Mat ℂ N m, InSchubert Y I → Y ∈ closure {Z | Pivots Z I}) ∧
      (∀ Y : Mat ℂ N m, Frame Y → Y.submatrix I.val id = 1 →
        (Pivots Y I ↔ ∃! x, chart I I x = Y)) ∧
      (∀ Y : Mat ℂ N m, InSchubert Y I →
        (plucker Y I = 0 ↔ ∃ J, Precedes J I ∧ InSchubert Y J)) ∧
      ∀ J, Precedes J I →
        (∀ Y : Mat ℂ N m, Y.submatrix J.val id = 1 →
          (InSchubert Y I ↔ ∃! x, chart I J x = Y)) ∧
        ∃ l, (J.val l).val + 1 = (I.val l).val ∧
          ∀ x, plucker (chart I J x) I = chart I J x (I.val l) l

abbrev Forms (F : Type) (m N k : ℕ) := Fin k → Pivot m N → F

def equations {F : Type} [Field F] {m N k : ℕ}
    (H : Forms F m N k) (Y : Mat F N m) (i : Fin k) : F :=
  ∑ I, H i I * plucker Y I

def sections {F : Type} [Field F] {m N k : ℕ} (H : Forms F m N k) :
    Set (Planes F m N) :=
  {W | ∃ Y : Mat F N m, Frame Y ∧ spanCols Y = W.val ∧ equations H Y = 0}

def schubertSections {m N k : ℕ} (I : Pivot m N) (H : Forms ℂ m N k) :
    Set (Planes ℂ m N) :=
  {W | ∃ Y : Mat ℂ N m, InSchubert Y I ∧ spanCols Y = W.val ∧ equations H Y = 0}

def simpleSection {m N k : ℕ} (I : Pivot m N) (H : Forms ℂ m N k) : Prop :=
  ∀ W ∈ schubertSections I H, ∃ x : Free I I → ℂ,
    spanCols (chart I I x) = W.val ∧ equations H (chart I I x) = 0 ∧
    Function.Bijective (fderiv ℂ (fun y => equations H (chart I I y)) x)

/-- A principal Zariski open subset witnessed by a nonzero polynomial
in the full tuple of coefficients. -/
def General {m N k : ℕ} (P : Forms ℂ m N k → Prop) : Prop :=
  ∃ D : MvPolynomial (Fin k × Pivot m N) ℂ, D ≠ 0 ∧
    ∀ H : Forms ℂ m N k, MvPolynomial.eval (fun ij => H ij.1 ij.2) D ≠ 0 → P H

def chains {m N : ℕ} (I : Pivot m N) : ℕ :=
  let k := weight I
  Set.ncard {c : Fin (k+1) → Pivot m N |
    weight (c 0) = 0 ∧ c (Fin.last k) = I ∧
    ∀ j : Fin k, Precedes (c j.castSucc) (c j.succ)}

def factorialMatrix {m N : ℕ} (I : Pivot m N) : Mat ℚ m m :=
  Matrix.of fun h j => if j.val ≤ (I.val h).val then
    1 / (Nat.factorial ((I.val h).val - j.val) : ℚ) else 0

def SchubertRecursion : Prop :=
  ∀ m N : ℕ, 0 < m → m ≤ N → ∀ I : Pivot m N,
    (weight I = 0 → chains I = 1) ∧
    (0 < weight I → chains I = ∑ J : Pivot m N, if Precedes J I then chains J else 0) ∧
    (chains I : ℚ) = (weight I).factorial * (factorialMatrix I).det ∧
    General (fun H : Forms ℂ m N (weight I) =>
      (schubertSections I H).Finite ∧ (schubertSections I H).ncard = chains I ∧
      simpleSection I H)

def hookProduct (m p : ℕ) : ℕ := ∏ i : Fin m, ∏ j : Fin p, (i.val + j.val + 1)

def ProductFormula : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    0 < count m p ∧ count m p = count p m ∧
    count m p * (∏ i ∈ Finset.range m, (p+i).factorial) =
      (m*p).factorial * ∏ i ∈ Finset.range m, i.factorial ∧
    count m p * hookProduct m p = (m*p).factorial ∧
    ∃ I : Pivot m (m+p), (∀ h, (I.val h).val = p + h.val) ∧
      weight I = m*p ∧ chains I = count m p

/-- Lemma A.1. The cardinality is that of a finite set of distinct planes. -/
def IntersectionNumber : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    General (fun H : Forms ℂ m (m+p) (m*p) =>
      (∀ i, H i ≠ 0) ∧ (sections H).Finite ∧ (sections H).ncard = count m p)

def hookMultiples (m p q : ℕ) : ℕ :=
  Set.ncard {u : Fin m × Fin p | q ∣ u.1.val + u.2.val + 1}

def ParityArithmetic : Prop :=
  (∀ m p q : ℕ, 0 < m → 0 < p → 2 ≤ q →
    let A := m / q
    let B := p / q
    let r := m % q
    let s := p % q
    hookMultiples m p q = A*B*q + A*s + B*r + (r+s-q) ∧
    hookMultiples m p q ≤ m*p / q ∧
    (m+p ≤ q → q ≤ m*p → hookMultiples m p q < m*p / q)) ∧
  (∀ m p : ℕ, 3 ≤ m → m ≤ p → ∃ k : ℕ, m+p ≤ 2^k ∧ 2^k ≤ m*p) ∧
  (∀ p : ℕ, 0 < p → count 1 p = 1 ∧
    count 2 p * (p+1) = Nat.choose (2*p) p ∧
    padicValNat 2 (count 2 p) + 1 = ((Nat.digits 2 (p+1)).count 1))

/-- Lemma A.2 covers all dimensions. It asserts no density converse. -/
def Parity : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (Odd (count m p) ↔ min m p = 1 ∨
      (min m p = 2 ∧ ∃ k : ℕ, max m p + 1 = 2^k))

end CriticalFeedback.Degree
