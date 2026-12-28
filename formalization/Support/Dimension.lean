module

public import Support.Transfer
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Section 4. Dimension tests in finite coefficient coordinates.
Semialgebraic conditions are encoded by the signs of finite families of
polynomials. No dimension oracle is used.
-/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology
open scoped Classical

namespace CriticalFeedback.Geometry

/-- Membership is constant on the sign classes of a finite polynomial family. -/
def Semialgebraic {ι : Type} (S : Set (ι → ℝ)) : Prop :=
  ∃ D : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
    (∀ f ∈ D, (MvPolynomial.eval x f = 0 ↔ MvPolynomial.eval y f = 0) ∧
      (0 < MvPolynomial.eval x f ↔ 0 < MvPolynomial.eval y f)) →
    (x ∈ S ↔ y ∈ S)

def DimLE {ι : Type} (S : Set (ι → ℝ)) (d : ℕ) : Prop :=
  ∀ i : Fin (d+1) → ι, interior ((fun x : ι → ℝ => x ∘ i) '' S) = ∅

def DimGE {ι : Type} (S : Set (ι → ℝ)) (d : ℕ) : Prop :=
  ∃ i : Fin d → ι, (interior ((fun x : ι → ℝ => x ∘ i) '' S)).Nonempty

def Smaller {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) : Prop :=
  Semialgebraic S ∧ interior S = ∅

/-- Algebraic dimension of the Zariski closure via coordinate independence. -/
def AlgDimLE {ι : Type} (S : Set (ι → ℂ)) (d : ℕ) : Prop :=
  ∀ i : Fin (d+1) → ι, ∃ f : MvPolynomial (Fin (d+1)) ℂ,
    f ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval (x ∘ i) f = 0

def RealCodim {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (c : ℕ) : Prop :=
  Semialgebraic S ∧ (S = ∅ ∨
    c ≤ Fintype.card ι ∧ DimLE S (Fintype.card ι - c))

def ComplexCodim {ι : Type} [Fintype ι] (S : Set (ι → ℂ)) (c : ℕ) : Prop :=
  S = ∅ ∨ c ≤ Fintype.card ι ∧ AlgDimLE S (Fintype.card ι - c)

def realCoords {ι : Type} (x : ι → ℂ) (j : Bool × ι) : ℝ :=
  if j.1 then (x j.2).im else (x j.2).re

def pairCoords {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim x y

/-- Homogeneous sections of O(e_i) via their affine polynomials including
zero. Missing high coefficients encode vanishing at infinity. -/
def Sections {F : Type} [CommRing F] {r k : ℕ} (e : Fin r → ℕ)
    (A : Mat (Polynomial F) r k) : Prop :=
  ∀ i j, (A i j).natDegree ≤ e i

abbrev Coord {r : ℕ} (e : Fin r → ℕ) (k : ℕ) :=
  (i : Fin r) × Fin (e i + 1) × Fin k

def coeffs {F : Type} [CommRing F] {r k : ℕ} (e : Fin r → ℕ)
    (A : Mat (Polynomial F) r k) (u : Coord e k) : F :=
  (A u.1 u.2.2).coeff u.2.1.val

def locus {F : Type} [CommRing F] {r : ℕ} (e : Fin r → ℕ) (k : ℕ)
    (P : Mat (Polynomial F) r k → Prop) : Set (Coord e k → F) :=
  {x | ∃ A, Sections e A ∧ P A ∧ x = coeffs e A}

/-- none is infinity. A nonzero section with all e zeros there is constant
in the affine chart. -/
def singleSupport (e : ℕ) (z : Option ℂ) (f : CPoly) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ f = C c * (match z with | none => 1 | some a => (X - C a) ^ e)

def defect {r : ℕ} (e : Fin r → ℕ) (t : ℕ) : ℕ :=
  ∑ i, (e i - t - 1)

def SectionsCount : Prop :=
  ∀ (r : ℕ) (e : Fin r → ℕ) (t : ℕ), 0 < r → IsLeast (Set.range e) t →
    let D := ∑ i, e i
    let δ := D + 1 - defect e t
    (∀ z : Option ℂ,
      ComplexCodim (locus e r (fun A => singleSupport D z A.det)) D ∧
      RealCodim (locus e r (fun A => singleSupport D z (A.det.map Complex.ofRealHom))) D) ∧
    ComplexCodim (locus e r (fun A => A.det = 0)) δ ∧
    RealCodim (locus e r (fun A => A.det = 0)) δ

/-- A map ⊕O(e_j) → ⊕O(f_i) has homogeneous entries of grade f_i − e_j.
An entry of negative grade must vanish identically. -/
def BundleMap {r s : ℕ} (e : Fin r → ℕ) (f : Fin s → ℕ)
    (P : Mat CPoly s r) : Prop :=
  ∀ i j, P i j = 0 ∨ (P i j).natDegree + e j ≤ f i

def fibre {r s : ℕ} (e : Fin r → ℕ) (f : Fin s → ℕ)
    (P : Mat CPoly s r) (z : Option ℂ) : Mat ℂ s r :=
  match z with
  | some a => atPoint P a
  | none => Matrix.of fun i j => (P i j).coeff (f i - e j)

def ExactSplit {j a q : ℕ} (s : Fin j → ℕ) (e : Fin a → ℕ) (f : Fin q → ℕ)
    (B : Mat CPoly a j) (P : Mat CPoly q a) : Prop :=
  j + q = a ∧ BundleMap s e B ∧ BundleMap e f P ∧ P * B = 0 ∧
    ∀ z : Option ℂ,
      Frame (fibre s e B z) ∧ (fibre e f P z).rank = q ∧
      spanCols (fibre s e B z) = LinearMap.ker (fibre e f P z).toLin'

def SectionsOnto {a q : ℕ} (e : Fin a → ℕ) (f : Fin q → ℕ)
    (P : Mat CPoly q a) : Prop :=
  ∀ k : ℕ, ∀ T : Mat CPoly q k, Sections f T →
    ∃ A : Mat CPoly a k, Sections e A ∧ P * A = T

def genericRank {a k : ℕ} (A : Mat CPoly a k) : ℕ :=
  (A.map (algebraMap CPoly (RatFunc ℂ))).rank

/-- A polynomial subbundle with the same generic fibre as A certifies the
saturation. Sections may have rank drops at individual points. -/
def Saturates {j a q k : ℕ} (s : Fin j → ℕ) (e : Fin a → ℕ) (f : Fin q → ℕ)
    (A : Mat CPoly a k) (B : Mat CPoly a j) (P : Mat CPoly q a)
    (D : Mat CPoly j k) : Prop :=
  ExactSplit s e f B P ∧ Sections s D ∧ A = B * D ∧ genericRank D = j

/-- Rank r−1 saturation for the singular determinant estimate, with a
surjective map on global sections and a possibly unequal list of row grades. -/
def LineQuotient : Prop :=
  ∀ (r : ℕ) (e : Fin r → ℕ) (t : ℕ), 0 < r → IsLeast (Set.range e) t →
    (∀ A : Mat CPoly r r, Sections e A → genericRank A + 1 = r →
      ∃ (s : Fin (r-1) → ℕ) (h : ℕ) (B : Mat CPoly r (r-1))
        (P : Mat CPoly 1 r) (D : Mat CPoly (r-1) r),
        t ≤ h ∧ h ≤ ∑ i, e i ∧ (∑ i, s i) + h = ∑ i, e i ∧
        Saturates s e (fun _ => h) A B P D ∧ SectionsOnto e (fun _ => h) P) ∧
    locus e r (fun A : Mat CPoly r r => A.det = 0) ⊆
      closure (locus e r (fun A : Mat CPoly r r => genericRank A + 1 = r))

end CriticalFeedback.Geometry
