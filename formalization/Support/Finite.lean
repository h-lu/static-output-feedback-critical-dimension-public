module

public import Support.Iterated

/-! Proposition 9.1, the imaginary-axis moment test and polynomial degree losses. -/
@[expose] public section
noncomputable section
open Polynomial

namespace CriticalFeedback.Reflection

/-- Averaging over ±i√(−v) retains exactly the even coefficient polynomial. -/
def meet (f : RPoly) : ℝ := shiftedMoment (evenPart f)
def meetSq (f : RPoly) : ℝ := meet (f * negArg f)

def ImaginaryMoments : Prop :=
  (∀ f : RPoly, meet f = mean (fun u =>
    let t := Complex.I * (Real.sqrt (3-u) : ℂ)
    ((f.eval₂ Complex.ofRealHom t + f.eval₂ Complex.ofRealHom (-t)).re / 2))) ∧
  (∀ f : RPoly, f ≠ 0 → 0 < meetSq f) ∧
  (∀ i : ℕ, (∀ k < 2*i, meet (X^k * hat i) = 0) ∧ meet (X^(2*i) * hat i) = 1) ∧
  (∀ i : ℕ, 1 ≤ i → (∀ k < 2*i-1, meet (X^k * (X * hat i)) = 0) ∧
    meet (X^(2*i-1) * (X * hat i)) = 1)

def FirstMoments : Prop :=
  ∀ (a : ℕ) (e : Grades) (x : Core), 1 ≤ a → e.ok a → x.ok e →
    (∀ k < e.p₀ a, meet (X^k * x.Y a (-1)) = 0) ∧
    (∀ k < e.p₀ a - 2, meet (X^k * x.D a (-1)) = 0)

/-- (9.2) and (9.3), written additively to preserve all degree information. -/
def DegreeErrors : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData), 1 ≤ a → e.ok a → l.ok a e →
    0 < meetSq (l.u*l.core.w) ∧
    meetSq (l.u*l.core.w) = meet (l.η * negArg l.core.w * l.D a) ∧ l.η ≠ 0 ∧
    l.η.natDegree + l.δ a e + 2*l.errU e + l.errW e = e.R ∧
    l.δ a e + 2*(l.errU e + l.errW e) ≤ 3

def reflectionDet (f g : RPoly) : RPoly := f * negArg g - g * negArg f

def ReflectedDivisibility : Prop :=
  ∀ (j : ℕ) (u w f g : RPoly), 1 ≤ j →
    u * negArg u * w = f * hat j + g * hat (j-1) →
      u * negArg u ∣ reflectionDet f g

def SimpleCases : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData), 1 ≤ a → e.ok a → l.ok a e →
    (Odd e.ℓ → 3 ≤ l.δ a e) ∧
    (Even e.ℓ → l.δ a e ≠ 1) ∧
    (l.δ a e = 0 → l.errU e = 0 ∧ l.errW e = 0) ∧
    (2 ≤ l.δ a e → l.errU e = 0 ∧ l.errW e = 0)

def Astar (j : ℕ) : ℝ := (S (j+1)).eval 3 / (S j).eval 3
def alphaStar : ℝ := (3 + Real.sqrt 5) / 2
def minimizer (j : ℕ) : RPoly := (hat (j+1) - C (Astar j)*hat j) /ₘ X

def NormMinimum : Prop :=
  ∀ j : ℕ, 5/2 < alphaStar ∧ alphaStar < Astar j ∧
    (minimizer j).Monic ∧ (minimizer j).natDegree = 2*j+1 ∧
    meetSq (minimizer j) = Astar j ∧
    ∀ T : RPoly, T.Monic → T.natDegree = 2*j+1 → Astar j ≤ meetSq T

/-- Even ℓ, δ=2 or 3. The constant-q option is ruled out by the reflected
determinant. The other option forces (9.6) and the norm inequality. -/
def EvenHigh : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData), 1 ≤ a → e.ok a → l.ok a e →
    Even e.ℓ → (l.δ a e = 2 ∨ l.δ a e = 3) →
    let j := e.p₀ a / 2
    ∃ f q₀ q₁ : ℝ, f ≠ 0 ∧ q₁ ≠ 0 ∧ l.δ a e = 3 ∧
      l.Y a = C f * hat j + (C q₀ + C q₁ * X) * hat (j+1) ∧
      let σ := q₀/q₁
      let z := q₁/f
      z = μ a + σ ∧ (σ = 0 ∨ 1 = μ a * z * (3 + σ*z)) ∧
      1 / (μ a * z) = meetSq (l.u*l.core.w) /
        (l.u.leadingCoeff * l.core.w.leadingCoeff)^2 ∧ Astar j ≤ 1 / (μ a * z)

def EvenBound : Prop :=
  ∀ (a j : ℕ) (x : ℝ), 1 ≤ a → j+1 ≤ L a → 0 < x → x ≤ (Astar j)⁻¹ →
    x < 1 ∧ x*(3-x) ≤ 1 - 1/((S (j+1)).eval 3)^2 ∧
    x*(3-x) + x^3 / (μ a)^2 < 1

def oddK (F₀ Z₀ : ℝ) := 1-Z₀ + F₀*(F₀+3)

def OddHigh : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData), 1 ≤ a → e.ok a → l.ok a e →
    Odd e.ℓ → l.δ a e = 3 →
    let j := (e.p₀ a+1)/2
    ∃ c F₀ Z₀ : ℝ, c ≠ 0 ∧
      C c * l.Y a = (C F₀ - C (μ a*Z₀) * X) * hat j + hat (j+1) ∧
      Z₀ = meetSq (l.u*l.core.w) / (l.u.leadingCoeff*l.core.w.leadingCoeff)^2 ∧
      Astar (j-1) ≤ Z₀ ∧ 5/2 < Z₀ ∧ F₀ = (μ a)^2 * Z₀*(Z₀-1) ∧
      0 < oddK F₀ Z₀ ∧ l.η.natDegree = 2 ∧
      ∃ b₁ B₁ C₁ : ℝ, b₁ = l.β' / l.η.leadingCoeff ∧
        l.η = C l.η.leadingCoeff * (X^2 + C B₁ * X + C C₁) ∧
        b₁ = -oddK F₀ Z₀ / Z₀ ∧ C₁ = B₁^2 - μ a * B₁ + 3

def strictExpr (m F₀ Z₀ B₁ θ v : ℝ) : ℝ :=
  let w := Z₀-1
  let N₁ := B₁^2 - m*(Z₀+1)*B₁ + 3
  m * (v+3+F₀+w*θ) * (v+N₁) + oddK F₀ Z₀ * (B₁+m*w) / w

def StrictOdd : Prop :=
  (∀ m F₀ Z₀ B₁ θ v : ℝ, 3 ≤ m → 5/2 < Z₀ → F₀ = m^2*Z₀*(Z₀-1) →
    0 ≤ v → 0 ≤ θ → θ ≤ 1 → 0 < strictExpr m F₀ Z₀ B₁ θ v) ∧
  (∀ (j : ℕ) (m F₀ Z₀ B₁ v : ℝ), 1 ≤ j → 3 ≤ m → 5/2 < Z₀ →
    F₀ = m^2*Z₀*(Z₀-1) → 0 ≤ v →
    let f := C F₀ - C (m*Z₀)*X
    let y := f*hat j + hat (j+1)
    let z := f*hat (j-1) + hat j
    let b₁ := -oddK F₀ Z₀ / Z₀
    let C₁ := B₁^2 - m*B₁ + 3
    let rhs := C b₁*y + (X^2 + C B₁*X + C C₁) * (C m*X*y-z)
    let θ := (S (j-1)).eval (v+3) / (S j).eval (v+3)
    0 < θ ∧ θ < 1 ∧
    (oddPart rhs).eval v = (S j).eval (v+3) * strictExpr m F₀ Z₀ B₁ θ v) ∧
  (∀ (u w : RPoly) (t : ℝ), u.eval t = 0 →
    (oddPart (u * negArg u * w)).eval (t^2) = 0)

/-- Proposition 9.1. All normalized data satisfying (8.16), including
degree drops before imposing rigidity and the possibility β'=0. -/
def Rigidity : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData), 1 ≤ a → e.ok a → l.ok a e → l.rigid a e

end CriticalFeedback.Reflection
