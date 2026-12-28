module

public import Support.Polynomials
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Equations (5.6)–(5.7) and common polynomial moment notation. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology MeasureTheory

namespace CriticalFeedback

/-- S 0 = 1, S 1 = u. The isolated negative index S_{-1} is zero. -/
def S : ℕ → RPoly
  | 0 => 1
  | 1 => X
  | n+2 => X * S (n+1) - S n

def weight (u : ℝ) : ℝ := Real.sqrt (4 - u^2) / (2 * Real.pi)

def mean (f : ℝ → ℝ) : ℝ := ∫ u in Set.Ioo (-2 : ℝ) 2, f u * weight u

def moment (f : RPoly) : ℝ := mean (fun u => f.eval u)

def Orthogonal (k : ℕ) (f : RPoly) : Prop :=
  ∀ g : RPoly, g.natDegree ≤ k → moment (f * g) = 0

def inside (u : ℝ) : Prop := -2 < u ∧ u < 2

/-- In this section generic means off a finite set on the open interval. -/
def OnSheets (P : ℝ → Prop) : Prop := {u | inside u ∧ ¬ P u}.Finite

def StrictSign (f : ℝ → ℝ) : Prop :=
  OnSheets (fun u => 0 < f u) ∨ OnSheets (fun u => f u < 0)

def ChebyshevMoments : Prop :=
  (∀ i, (S i).Monic ∧ (S i).natDegree = i ∧
    ∀ y : ℂ, y ≠ 0 → y ≠ 1 → y ≠ -1 →
      (S i).eval₂ Complex.ofRealHom (y + y⁻¹) =
        (y^(i+1) - (y⁻¹)^(i+1)) / (y - y⁻¹)) ∧
  (∀ i j, moment (S i * S j) = if i = j then 1 else 0) ∧
  (∀ f : RPoly, f ≠ 0 → 0 < moment (f^2))

abbrev Row := Fin 3 → RPoly
abbrev Rows := Fin 4 → Row

def cross {F : Type} [CommRing F] (v w : Fin 3 → F) : Fin 3 → F :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

def dot {F : Type} [CommRing F] (v w : Fin 3 → F) : F := ∑ j, v j * w j

def rowDeriv (A : Row) : Row := fun j => derivative (A j)

def evalRow (A : Row) (u : ℝ) : Fin 3 → ℝ := fun j => (A j).eval u

def rowBound (d : ℕ) (A : Row) : Prop := ∀ j, (A j).natDegree ≤ d

def rowNorm (A : Row) : ℝ := Real.sqrt (∑ j, coeffNorm (A j)^2)

def rowW (A : Row) : RPoly := dot A (cross (rowDeriv A) (rowDeriv (rowDeriv A)))

def Primitive (A : Row) : Prop :=
  ∀ g : RPoly, (∀ j, g ∣ A j) → IsUnit g

def polyRowLimit (d : ℕ) (A : ℕ → Row) (B : Row) : Prop :=
  ∀ j, PolyLimit d (fun n => A n j) (B j)

def orthogonalRow (k : ℕ) (A : Row) : Prop := ∀ j, Orthogonal k (A j)

end CriticalFeedback
