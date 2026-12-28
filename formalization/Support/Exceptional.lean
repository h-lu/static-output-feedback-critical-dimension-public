module

public import Support.Finite
public import Support.Dimension

/-! Section 10.2. The exceptional functionals and the opposite-root alternatives. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Reflection

def Hsharp {F : Type} [Field F] (c D : Polynomial F) : Polynomial F :=
  c * D * D.comp (-X)

/-- Apply the functional in y to (H(y)−H(x))/(x−y). For a monomial y^i the
coefficient of y^k in the divided difference is −x^(i−1−k) for k<i. -/
def piStar {F : Type} [Field F] (a : ℕ) (M : Moments F a)
    (H : Polynomial F) : Polynomial F :=
  -∑ k : Fin (40*d a+1), C (M k) *
    ∑ i ∈ Finset.range (H.natDegree+1),
      if k.val < i then C (H.coeff i) * X^(i-1-k.val) else 0

/-- The factor c has full degree g and is nonzero even when g = 0. -/
def sharpCond {F : Type} [Field F] (a : ℕ) (e : Grades) (M : Moments F a)
    (c D : Polynomial F) : Prop :=
  let H := Hsharp c D
  let P := piStar a M H
  c ≠ 0 ∧ c.natDegree = e.g ∧ D.natDegree = e.gap ∧ D.coeff (e.gap-1) = 0 ∧
    (∀ k < e.g, applyMom a M (X^k*H) = 0) ∧ D ∣ P * P.comp (-X)

def alternant (a : ℕ) (e : Grades) (α : Fin (e.ℓ+1) → ℂ) : ℂ :=
  (Matrix.of fun i (j : Fin (e.ℓ+1)) =>
    if j.val = e.ℓ then (α i)^(2*r a) else (α i)^(2*j.val)).det

def Paired (a : ℕ) (e : Grades) (D P : CPoly) (α : Fin (e.ℓ+1) → ℂ) : Prop :=
  (∀ i, α i ≠ 0) ∧ Function.Injective (fun i => (α i)^2) ∧
  D = C D.leadingCoeff * ∏ i, ((X - C (α i)) * (X + C (α i))) ∧
  (∀ i, (P * P.comp (-X)).eval (α i) = 0 ∧
    (derivative (P * P.comp (-X))).eval (α i) ≠ 0 ∧
    (derivative (P * P.comp (-X))).eval (-α i) ≠ 0) ∧
  alternant a e α ≠ 0

def Tests (a g h : ℕ) (H U : CPoly) (M : Moments ℂ a) :
    (Fin g → ℂ) × (Fin h → ℂ) :=
  (fun i => applyMom a M (X^i.val * H),
   fun i => ((piStar a M H) %ₘ U).coeff i.val)

/-- The g+h linear conditions have full rank for every allowed monic divisor. -/
def IndependentConditions : Prop :=
  ∀ (a : ℕ) (e : Grades) (c D U : CPoly), 1 ≤ a → e.ok a →
    c.Monic → c.natDegree = e.g → D.Monic → D.natDegree = e.gap →
    U.Monic → U ∣ Hsharp c D →
    Function.Surjective (Tests a e.g U.natDegree (Hsharp c D) U)

def pattern {q : ℕ} (D : CPoly) (α : Fin q → ℂ) (m : ℕ)
    (u v : Fin q → ℕ) : Prop :=
  (∀ i, α i ≠ 0 ∧ 0 < u i + v i) ∧ Function.Injective (fun i => (α i)^2) ∧
    D = X^m * ∏ i, ((X - C (α i))^(u i) * (X + C (α i))^(v i))

def requiredRoots {q : ℕ} (m : ℕ) (u v : Fin q → ℕ) : ℕ :=
  (m+1)/2 + ∑ i, max (u i) (v i)

def Allocation : Prop :=
  ∀ D P : CPoly, D.Monic → 1 ≤ D.natDegree → D.coeff (D.natDegree-1) = 0 →
    D ∣ P * P.comp (-X) →
    (∃ (q m : ℕ) (α : Fin q → ℂ) (u v : Fin q → ℕ), pattern D α m u v) ∧
    ∀ (q m : ℕ) (α : Fin q → ℂ) (u v : Fin q → ℕ), pattern D α m u v →
      q ≤ requiredRoots m u v ∧
      (∑ i, ((u i : ℂ) - v i)*α i) = 0 ∧
      ∃ U : CPoly, U.Monic ∧ U ∣ D * D.comp (-X) ∧ U ∣ P ∧
        U.natDegree = requiredRoots m u v

def Exceptional (a : ℕ) (e : Grades) : Set (Moments ℂ a) :=
  {M | ∃ c D : CPoly, c.Monic ∧ D.Monic ∧ sharpCond a e M c D ∧
    ¬ ∃ α, Paired a e D (piStar a M (Hsharp c D)) α}

def Generic (a : ℕ) (M : Moments ℝ a) : Prop :=
  ∀ (e : Grades), e.ok a → Even e.ℓ → (Complex.ofReal ∘ M) ∉ Exceptional a e

/-- The exceptional union is controlled by one polynomial chosen before all
grade data. The complex estimate is codimension at least one. -/
def GeneralFunctional : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    (∀ e : Grades, e.ok a → Even e.ℓ →
      Geometry.ComplexCodim (Exceptional a e) 1 ∧
      (∃ α, alternant a e α ≠ 0)) ∧
    (∃ F : MvPolynomial (Fin (40*d a+1)) ℂ, F ≠ 0 ∧
      ∀ M : Moments ℂ a, MvPolynomial.eval M F ≠ 0 →
        ∀ e : Grades, e.ok a → Even e.ℓ → M ∉ Exceptional a e) ∧
    ∃ M : Moments ℝ a, Positive a M ∧ Generic a M

def RealSharpPairs : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (c D : RPoly),
    1 ≤ a → e.ok a → Even e.ℓ → Generic a M → sharpCond a e M c D →
    ∃ α, Paired a e (D.map Complex.ofRealHom)
      ((piStar a M (Hsharp c D)).map Complex.ofRealHom) α

end CriticalFeedback.Reflection
