module

public import Support.Transfer
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! Fixed-grade real coefficient conventions for the limiting constructions. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology

namespace CriticalFeedback

def Independent (f g : RPoly) : Prop :=
  ∀ a b : ℝ, C a * f + C b * g = 0 → a = 0 ∧ b = 0

def Triple (f g h : RPoly) : Prop :=
  ∀ a b c : ℝ, C a * f + C b * g + C c * h = 0 → a = 0 ∧ b = 0 ∧ c = 0

def evenPart (f : RPoly) : RPoly :=
  ∑ i ∈ Finset.range (f.natDegree+1), monomial i (f.coeff (2*i))

def oddPart (f : RPoly) : RPoly :=
  ∑ i ∈ Finset.range (f.natDegree+1), monomial i (f.coeff (2*i+1))

def sqSub (f : RPoly) : RPoly := f.comp (X ^ 2)

def negArg (f : RPoly) : RPoly := f.comp (-X)

def dilate (t : ℝ) (f : RPoly) : RPoly := f.comp (C t * X)

def EvenOddIdentities : Prop :=
  ∀ f : RPoly, f = sqSub (evenPart f) + X * sqSub (oddPart f) ∧
    (∀ i, (evenPart f).coeff i = f.coeff (2*i) ∧
      (oddPart f).coeff i = f.coeff (2*i+1))

def coeffNorm (f : RPoly) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range (f.natDegree+1), f.coeff i ^ 2)

def coeffDot (d : ℕ) (f g : RPoly) : ℝ :=
  ∑ i ∈ Finset.range (d+1), f.coeff i * g.coeff i

/-- Coefficient convergence inside P_d, including jumps down in degree. -/
def Converges {ι : Type} (l : Filter ι) (d : ℕ) (f : ι → RPoly) (g : RPoly) : Prop :=
  g.natDegree ≤ d ∧ (∀ᶠ i in l, (f i).natDegree ≤ d) ∧
    ∀ j : ℕ, Tendsto (fun i => (f i).coeff j) l (𝓝 (g.coeff j))

def PolyLimit (d : ℕ) (f : ℕ → RPoly) (g : RPoly) : Prop := Converges atTop d f g

def coeffO {ι : Type} (l : Filter ι) (f : ι → RPoly) (g : ι → ℝ) : Prop :=
  Asymptotics.IsBigO l (fun i => coeffNorm (f i)) g

def coeffLittleO {ι : Type} (l : Filter ι) (f : ι → RPoly) (g : ι → ℝ) : Prop :=
  Asymptotics.IsLittleO l (fun i => coeffNorm (f i)) g

def column {r c : ℕ} (Y : Mat ℝ r c) (j : Fin c) : RPoly :=
  ∑ i, monomial i.val (Y i j)

def polyVect (n : ℕ) (f : RPoly) : Fin n → ℝ := fun i => f.coeff i.val

def tripleFrame (n : ℕ) (f g h : RPoly) : Mat ℝ n 3 :=
  Matrix.of fun i j => ![polyVect n f i, polyVect n g i, polyVect n h i] j

def ThreeFrameTest : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ Y : Mat ℝ n 3, Frame Y ↔ Triple (column Y 0) (column Y 1) (column Y 2)) ∧
    ∀ f g h : RPoly, f.natDegree < n → g.natDegree < n → h.natDegree < n →
      (Frame (tripleFrame n f g h) ↔ Triple f g h)

end CriticalFeedback
