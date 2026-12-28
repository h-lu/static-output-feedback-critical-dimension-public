module

public import Support.Dimension

/-! Section 4, steps 1–3. Generic complex rank, saturation and splitting cost. -/
@[expose] public section
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback.Geometry

def BadComplex {a b : ℕ} (Z : Mat CPoly a (a+b)) : Prop :=
  ∃ Y : BasisMat ℂ a b, Frame Y ∧
    ∃ c : ℂ, planeDet Z Y = C c * X ^ (a*(2*b))

def ComplexPlanes : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    let d := 2*b
    let e : Fin a → ℕ := fun _ => d
    (∀ Y : BasisMat ℂ a b, Frame Y →
      ComplexCodim (locus e (a+b) (fun Z =>
        ∃ c : ℂ, planeDet Z Y = C c * X ^ (a*d))) (a*d)) ∧
    ComplexCodim (locus e (a+b) BadComplex) (a*d - a*b) ∧
    ∀ Z : Mat CPoly a (a+b), entriesLE d Z → ¬ BadComplex Z →
      ∀ j : ℕ, j ≤ a → ∀ W : Mat ℂ (a+b) j, Frame W →
        genericRank (Z * W.map C) = j

def excess {q : ℕ} (f : Fin q → ℕ) : ℕ := ∑ i, ∑ k, (f i - f k - 1)

def HomDimension {r s : ℕ} (e : Fin r → ℕ) (f : Fin s → ℕ) : ℕ :=
  ∑ i, ∑ j, (f i + 1 - e j)

def SplitType {a j q : ℕ} (d t : ℕ) (f : Fin q → ℕ) (A : Mat CPoly a j) : Prop :=
  ∃ (s : Fin j → ℕ) (B : Mat CPoly a j) (P : Mat CPoly q a) (D : Mat CPoly j j),
    (∑ i, s i) = t ∧ Saturates s (fun _ => d) f A B P D

/-- Includes j=0. Conditions at infinity are part of ExactSplit. -/
def QuotientSplitting : Prop :=
  ∀ (a j q d : ℕ), 0 < a → 0 < q → j+q = a →
    ∀ A : Mat CPoly a j, entriesLE d A → genericRank A = j →
      ∃ (s : Fin j → ℕ) (f : Fin q → ℕ)
        (B : Mat CPoly a j) (P : Mat CPoly q a) (D : Mat CPoly j j),
        Saturates s (fun _ => d) f A B P D ∧ D.det ≠ 0 ∧
        (∑ i, s i) ≤ j*d ∧ (∀ i, d ≤ f i) ∧
        (∑ i, s i) + (∑ i, f i) = a*d ∧
        SectionsOnto (fun _ => d) f P

/-- The arithmetic is over ℤ to avoid premature truncation of subtractions. -/
def SplittingCost : Prop :=
  ∀ (a j q d t : ℕ) (f : Fin q → ℕ), 0 < a → 0 < q → j+q = a →
    t ≤ j*d → (∀ i, d ≤ f i) → (∑ i, f i) + t = a*d →
    HomDimension f f = q^2 + excess f ∧
    HomDimension (fun _ : Fin a => d) f = a * (q+j*d-t) ∧
    (a : ℤ)*j*((d : ℤ)+1) - a*((q : ℤ)+(j : ℤ)*d-t) +
      (q : ℤ)^2 + excess f - j*((j : ℤ)+t) = (q : ℤ)*t + excess f ∧
    ComplexCodim (locus (fun _ : Fin a => d) j (SplitType d t f)) (q*t + excess f)

def part (φ : ℂ → ℝ) (g : CPoly) : RPoly :=
  ∑ i ∈ Finset.range (g.natDegree+1), monomial i (φ (g.coeff i))

def conjugate (g : CPoly) : CPoly := g.map (starRingEnd ℂ)

def realStack {a k : ℕ} (T : Mat CPoly a k) : Mat RPoly (2*a) k :=
  (stack (T.map (part Complex.re)) (T.map (part Complex.im))).submatrix
    (finCongr (Nat.two_mul a)) id

def doubleGrade {q : ℕ} (f : Fin q → ℕ) (i : Fin (2*q)) : ℕ :=
  Sum.elim f f (finSumFinEquiv.symm (finCongr (Nat.two_mul q) i))

def ResidualSections : Prop :=
  ∀ (a q d : ℕ) (f : Fin q → ℕ) (P : Mat CPoly q a), 0 < q →
    BundleMap (fun _ => d) f P → SectionsOnto (fun _ => d) f P →
      ∀ W : Mat RPoly (2*q) (2*q), Sections (doubleGrade f) W →
        ∃ T : Mat CPoly a (2*q), entriesLE d T ∧ realStack (P*T) = W

def costNonzero (a q d t : ℕ) (H : ℕ) := 2*a*d + 2*(q-1)*t + 2*H

def costZero (a q d t : ℕ) := 2*a*d + 2*(q-1)*t + 1

/-- The residual nonzero target has all zeros at zero, including the
grade check. The other case is the identically zero determinant. -/
def ResidualCost : Prop :=
  ∀ (a j q d t : ℕ) (f : Fin q → ℕ), 0 < q → j+q = a →
    t ≤ j*d → (∀ i, d ≤ f i) → (∑ i, f i) + t = a*d →
    let e := 2*(a*d-t)
    let H := excess f
    (∀ u, IsLeast (Set.range f) u → defect f u ≤ H) ∧
    RealCodim (locus (doubleGrade f) (2*q) (fun A =>
      ∃ c : ℝ, c ≠ 0 ∧ A.det = C c * X^e)) e ∧
    RealCodim (locus (doubleGrade f) (2*q) (fun A => A.det = 0)) (e+1-2*H) ∧
    2*(q*t+H) + e = costNonzero a q d t H ∧
    2*(q*t+H) + e + 1 = costZero a q d t + 2*H

end CriticalFeedback.Geometry
