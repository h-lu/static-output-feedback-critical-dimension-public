module

public import Support.Degree

/-! Proposition 2.5. Distinguish an open set of plants from a generic set of forms. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical

namespace CriticalFeedback.Degree

def complexPlant {m p : ℕ} (S : Plant m p) : PlantOver ℂ m p :=
  (S.1.map Complex.ofReal, S.2.1.map Complex.ofReal, S.2.2.map Complex.ofReal)

def exceptional (m p : ℕ) : Set (PlantOver ℂ m p) :=
  {S | ∃ Y : BasisMat ℂ m p, Frame Y ∧ extended S Y = 0}

def good (m p : ℕ) : Set (Plant m p) := {S | complexPlant S ∉ exceptional m p}

abbrev PlantCoord (m p : ℕ) :=
  (Fin (m*p) × Fin (m*p)) ⊕ (Fin (m*p) × Fin p) ⊕ (Fin m × Fin (m*p))

def fields {m p : ℕ} (S : PlantOver ℂ m p) : PlantCoord m p → ℂ
  | .inl (i,j) => S.1 i j
  | .inr (.inl (i,j)) => S.2.1 i j
  | .inr (.inr (i,j)) => S.2.2 i j

def ExceptionalProjection : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∃ E : Set (MvPolynomial (PlantCoord m p) ℂ),
      ∀ S : PlantOver ℂ m p, S ∈ exceptional m p ↔
        ∀ f ∈ E, MvPolynomial.eval (fields S) f = 0) ∧
    (∃ S : Plant m p, S ∈ good m p) ∧ IsOpen (good m p) ∧ Dense (good m p)

def wronskianRows (m p : ℕ) : Mat RPoly m (m+p) :=
  Matrix.of fun i j => (fun f : RPoly => derivative f)^[i.val] (X ^ j.val)

def columnPoly {m N : ℕ} (Y : Mat ℂ N m) (j : Fin m) : CPoly :=
  ∑ i, C (Y i j) * X ^ i.val

def IncreasingDegrees {m N : ℕ} (Y : Mat ℂ N m) : Prop :=
  StrictMono (fun j => (columnPoly Y j).natDegree)

def WronskianLeading : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ Y : BasisMat ℂ m p, Frame Y →
    (∃ U : Mat ℂ m m, U.det ≠ 0 ∧ IncreasingDegrees (Y * U)) ∧
    let f := planeDet (complexRows (wronskianRows m p)) Y
    let d := fun j => (columnPoly Y j).natDegree
    f ≠ 0 ∧ f.natDegree ≤ m*p ∧
    (IncreasingDegrees Y →
      f.natDegree + Nat.choose m 2 = ∑ j, d j ∧
      f.leadingCoeff = (∏ j, (columnPoly Y j).leadingCoeff) *
        ∏ i, ∏ j, if i < j then (d j : ℂ) - d i else 1)

def WronskianWitness : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    let V := wronskianRows m p
    BaseFree (complexRows V) ∧ minorsLE (m*p) V ∧
    ∃ (U : Mat RPoly m m) (D : Mat ℝ (m+p) (m+p)),
      Unimodular U ∧ D.det ≠ 0 ∧
      let W := U * V * D.map C
      Normalized W ∧ BaseFree (complexRows W) ∧ realization W ∈ good m p

def complexForms {m N k : ℕ} (H : Forms ℝ m N k) : Forms ℂ m N k :=
  fun i I => H i I

def RealDescent : Prop :=
  ∀ m N : ℕ, 0 < m → m ≤ N →
    (∀ Y : Mat ℂ N m, Frame Y →
      (spanCols (Y.map star) = spanCols Y ↔
        ∃ Z : Mat ℝ N m, Frame Z ∧ spanCols (Z.map Complex.ofReal) = spanCols Y)) ∧
    ∀ (k : ℕ) (H : Forms ℝ m N k),
      (∀ Y : Mat ℂ N m, equations (complexForms H) Y = 0 →
        equations (complexForms H) (Y.map star) = 0) ∧
      ((sections (complexForms H)).Finite → Odd (sections (complexForms H)).ncard →
        (sections H).Nonempty)

def Approximation : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∃ G : Set (Forms ℝ m (m+p) (m*p)), IsOpen G ∧ Dense G ∧
      ∀ H ∈ G, (sections (complexForms H)).Finite ∧
        (sections (complexForms H)).ncard = count m p) ∧
    IsClosed {H : Forms ℝ m (m+p) (m*p) | (sections H).Nonempty} ∧
    (Odd (count m p) → ∀ H : Forms ℝ m (m+p) (m*p),
      ∃ Y ∈ stiefel m (m+p), equations H Y = 0)

/-- The lower n coefficients are compared with det(H) times the prescribed
target. Allocation of these equations never changes the good plant locus. -/
def TargetForms : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∀ (F : Type) [Field F] (S : PlantOver F m p),
      ∃ H : Forms F m (m+p) (m*p+1), ∀ Y : BasisMat F m p,
        ∀ i, equations H Y i = (extended S Y).coeff i.val) ∧
    ∀ (S : Plant m p) (T : RPoly), T.Monic → T.natDegree = m*p →
      ∃ H : Forms ℝ m (m+p) (m*p), ∀ Y : BasisMat ℝ m p, Frame Y →
        (∀ i, equations H Y i =
          (extended S Y).coeff i.val - (upper Y).det * T.coeff i.val) ∧
        (equations H Y = 0 ↔ ∃ c : ℝ, extended S Y = C c * T) ∧
        (S ∈ good m p → equations H Y = 0 →
          (upper Y).det ≠ 0 ∧ (closedLoop S (lower Y * (upper Y)⁻¹)).charpoly = T)

/-- Proposition 2.5, with the explicit shared locus. -/
def OddAssignment : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p → Odd (count m p) →
    IsOpen (good m p) ∧ Dense (good m p) ∧
    ∀ S ∈ good m p, ∀ T : RPoly, T.Monic → T.natDegree = m*p →
      ∃ K : Gain m p, (closedLoop S K).charpoly = T

end CriticalFeedback.Degree
