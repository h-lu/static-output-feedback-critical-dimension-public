module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Topology.Instances.Matrix

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Generic stabilizability by real static output feedback

Haibo Lu, *A classification of generic stabilizability by real static output
feedback at the critical dimension*, 28 December 2026, Theorem 1.1,
its openness and density consequences, and Corollary 1.2.

The dimensions range over all positive ordered pairs. The degree is computed
in ℕ and the exact product identity is part of the first target. Every plane
is represented by an arbitrary full column rank matrix, with no invertibility
condition on the top block. The three signatures are open for semantic review.
-/

@[expose] public section
noncomputable section

namespace CriticalFeedback

/-- All real plants (A,B,C), with the entrywise Euclidean product topology. -/
abbrev Plant (m p : ℕ) :=
  Matrix (Fin (m * p)) (Fin (m * p)) ℝ ×
  Matrix (Fin (m * p)) (Fin p) ℝ × Matrix (Fin m) (Fin (m * p)) ℝ

/-- Every real constant gain from the output space to the input space. -/
abbrev Gain (m p : ℕ) := Matrix (Fin p) (Fin m) ℝ

/-- State matrix with feedback u = K y, y = C x. -/
def closedLoop {m p : ℕ} (S : Plant m p) (K : Gain m p) :
    Matrix (Fin (m * p)) (Fin (m * p)) ℝ :=
  S.1 + S.2.1 * K * S.2.2

/-- Complex spectrum after entrywise inclusion of the real matrix. -/
def complexSpectrum {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Set ℂ :=
  spectrum ℂ (L.map Complex.ofReal)

/-- Largest real part of a complex eigenvalue. Positive dimension guarantees
nonemptiness. Both that fact and finiteness are supplied to the maximum. -/
def abscissa {n : ℕ} (hn : 0 < n) (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let finite : (Complex.re '' complexSpectrum L).Finite :=
    (Matrix.finite_spectrum (L.map Complex.ofReal)).image Complex.re
  let inhabited : (Complex.re '' complexSpectrum L).Nonempty :=
    Set.Nonempty.image Complex.re
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (L.map Complex.ofReal))
  finite.toFinset.max' (finite.toFinset_nonempty.mpr inhabited)

/-- The set S_{m,p} of plants admitting a strictly stable real static gain. -/
def stabilizable (m p : ℕ) (hm : 0 < m) (hp : 0 < p) : Set (Plant m p) :=
  {S | ∃ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop S K) < 0}

/-- Even with zero gain, the open-loop state matrix may already be stable. -/
def stableOpenLoop (m p : ℕ) (hm : 0 < m) (hp : 0 < p) : Set (Plant m p) :=
  {S | abscissa (Nat.mul_pos hm hp) S.1 < 0}

namespace Degree

/-- Schubert's product (1.1). The first target also requires exact division. -/
def count (m p : ℕ) : ℕ :=
  ((m*p).factorial * ∏ i ∈ Finset.range m, i.factorial) /
    (∏ i ∈ Finset.range m, (p+i).factorial)

end Degree

open Matrix Polynomial Filter Topology

abbrev Mat (F : Type) (r c : ℕ) := Matrix (Fin r) (Fin c) F
abbrev RPoly := Polynomial ℝ
abbrev CPoly := Polynomial ℂ
abbrev BasisMat (F : Type) (m p : ℕ) := Mat F (m + p) m

/-- Column rank, with no restriction on the first m rows. -/
def Frame {F : Type} [inst : Field F] {N m : ℕ} (Y : Mat F N m) : Prop :=
  Y.rank = m

/-- Ordered column indices, allowing repeated indices in bounds on *all* minors.
Repeated indices merely give the zero minor. -/
def minor {F : Type} [inst : CommRing F] {r c : ℕ} (V : Mat F r c)
    (I : Fin r → Fin c) : F := (V.submatrix id I).det

def minorsLE {F : Type} [inst : CommRing F] {r c : ℕ} (d : ℕ)
    (V : Mat (Polynomial F) r c) : Prop := ∀ I, (minor V I).natDegree ≤ d

def planeDet {F : Type} [inst : Field F] {m N : ℕ} (V : Mat (Polynomial F) m N)
    (Y : Mat F N m) : Polynomial F := (V * Y.map C).det

def BaseFree {F : Type} [inst : Field F] {m N : ℕ} (V : Mat (Polynomial F) m N) : Prop :=
  ∀ Y : Mat F N m, Frame Y → planeDet V Y ≠ 0

def OffLine (f t : RPoly) : Prop := ∀ c : ℝ, f ≠ C c * t

namespace Degree

def complexRows {m N : ℕ} (V : Mat RPoly m N) : Mat CPoly m N :=
  V.map (Polynomial.map Complex.ofRealHom)

end Degree

/-- Every common polynomial divisor is a unit. Over ℝ[t] this says that the
monic gcd is one. Both the degree bound and its attainment are required. -/
def Admissible {m p : ℕ} (V : Mat RPoly m (m+p)) : Prop :=
  (∀ g : RPoly, (∀ I, g ∣ minor V I) → IsUnit g) ∧
  minorsLE (m*p) V ∧ (∃ I, (minor V I).natDegree = m*p)

/-- Theorem 1.1, including (1.1), the arithmetic criterion and (1.2).
One dense open set works for all targets. The negative open set may depend
on M and must work simultaneously for every real gain. -/
theorem theorem_1_1 :
    ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
      0 < Degree.count m p ∧
      Degree.count m p * (∏ i ∈ Finset.range m, (p+i).factorial) =
        (m*p).factorial * (∏ i ∈ Finset.range m, i.factorial) ∧
      (Dense (stabilizable m p hm hp) ↔ Odd (Degree.count m p)) ∧
      (Odd (Degree.count m p) ↔ min m p = 1 ∨
        (min m p = 2 ∧ ∃ j : ℕ, 2 ≤ j ∧ max m p = 2 ^ j - 1)) ∧
      (Odd (Degree.count m p) →
        ∃ V : Set (Plant m p), IsOpen V ∧ Dense V ∧
          ∀ S ∈ V, ∀ T : Polynomial ℝ, T.Monic → T.natDegree = m * p →
            ∃ K : Gain m p, (closedLoop S K).charpoly = T) ∧
      (Even (Degree.count m p) →
        ∀ M : ℝ, 0 < M → ∃ U : Set (Plant m p), U.Nonempty ∧ IsOpen U ∧
          ∀ S ∈ U, ∀ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop S K) > M) := by
  sorry

/-- The paragraph following Theorem 1.1 and its density consequences.
The stable open-loop subset is present in both classes. -/
theorem density_classification :
    ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
      IsOpen (stabilizable m p hm hp) ∧
      (stableOpenLoop m p hm hp).Nonempty ∧
      IsOpen (stableOpenLoop m p hm hp) ∧
      stableOpenLoop m p hm hp ⊆ stabilizable m p hm hp ∧
      (Dense (stabilizable m p hm hp) ↔ min m p = 1 ∨
        (min m p = 2 ∧ ∃ j : ℕ, 2 ≤ j ∧ max m p = 2 ^ j - 1)) ∧
      (¬ Dense (stabilizable m p hm hp) ↔ Even (Degree.count m p)) := by
  sorry

/-- Corollary 1.2. The odd hypothesis tests only real base points.
The even witness has no complex base point and omits every scalar multiple
of t^(mp) on every real plane, including the zero polynomial. -/
theorem corollary_1_2 :
    ∀ m p : ℕ, 0 < m → 0 < p →
      (Odd (Degree.count m p) →
        ∀ V : Mat RPoly m (m+p), Admissible V → BaseFree V →
          ∀ T : RPoly, T ≠ 0 → T.natDegree ≤ m*p →
            ∃ (Y : BasisMat ℝ m p) (c : ℝ),
              Frame Y ∧ c ≠ 0 ∧ planeDet V Y = C c * T) ∧
      (Even (Degree.count m p) →
        ∃ V : Mat RPoly m (m+p), Admissible V ∧ BaseFree (Degree.complexRows V) ∧
          ∀ Y : BasisMat ℝ m p, Frame Y → OffLine (planeDet V Y) (X ^ (m*p))) := by
  sorry

end CriticalFeedback
