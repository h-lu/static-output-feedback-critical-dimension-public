module

public import Support.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Section 10.3. The order of separation and the final alternant. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology Asymptotics

namespace CriticalFeedback.Reflection

def order (a : ℕ) (e : Grades) := 2*e.g + 2 + 2*r a + 1

def evenProduct (P : RPoly) := P * negArg P

def diffQuot (P : RPoly) (x y : ℂ) : ℂ :=
  if x = y then atC (derivative P) x else (atC P x - atC P y) / (x-y)

def Track (a : ℕ) (e : Grades) (ρ : ℕ → ℝ) (v : ℕ → Chart)
    (z : ℕ → ℂ) (α : ℂ) : Prop :=
  Tendsto z atTop (𝓝 α) ∧
  ∀ᶠ i in atTop, atC ((v i).core.barD e a (-1)) (ρ i * z i) = 0

def RootTracks : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Chart) (c D : RPoly),
    1 ≤ a → e.ok a → Tendsto ρ atTop (𝓝[>] 0) → SharpLimit a e M y χ ρ v c D →
    ∀ α : ℂ, atC D α = 0 → atC (derivative D) α ≠ 0 →
      ∃ z, Track a e ρ v z α

def RootSeparation : Prop :=
  ∀ (a : ℕ) (e : Grades) (M : Moments ℝ a) (y χ : Weights a)
    (ρ : ℕ → ℝ) (v : ℕ → Chart) (l : FiniteData) (c D : RPoly)
    (α : ℂ) (z w : ℕ → ℂ),
    1 ≤ a → e.ok a → Positive a M → Rule a M y χ →
    recovered a e y χ ρ v l → l.ok a e → l.rigid a e →
    SharpLimit a e M y χ ρ v c D → Track a e ρ v z α → Track a e ρ v w (-α) →
    let P := evenProduct (piStar a M (Hsharp c D))
    let Pρ := fun i => evenProduct (piScale a e y χ (ρ i) (v i))
    atC (derivative P) α ≠ 0 →
    (∀ t ∈ ({z,w} : Set (ℕ → ℂ)),
      IsBigO atTop (fun i => atC ((v i).core.barY e a (-1)) (ρ i * t i))
        (fun i => (ρ i)^(2*r a+1)) ∧
      IsBigO atTop (fun i => atC (Pρ i) (t i)) (fun i => (ρ i)^(order a e))) ∧
    Tendsto (fun i => diffQuot (Pρ i) (z i) (-w i)) atTop (𝓝 (atC (derivative P) α)) ∧
    IsBigO atTop (fun i => z i + w i) (fun i => (ρ i)^(order a e))

def oddExpression (a : ℕ) (e : Grades) (v : Chart) (ρ : ℝ) (z : ℂ) : ℂ :=
  let x := ρ * z
  atC (v.core.barY e a (-1)) x +
    x^(2*r a+1) * atC (hSharp e v.core) x / atC (unitFactor a) x

def scaledOdd (a : ℕ) (e : Grades) (ρ : ℝ) (k : Fin e.ℓ) : RPoly :=
  C ((ρ^(2*k.val+1))⁻¹) * dilate ρ (basisOdd a e k)

def OddBasis : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData) (ρ : ℕ → ℝ) (v : ℕ → Chart),
    1 ≤ a → e.ok a → l.ok a e → l.rigid a e →
    Tendsto ρ atTop (𝓝[>] 0) → coreLimit e (fun i => (v i).core) l.core →
    (∀ k, PolyLimit (e.M a - 1) (fun i => scaledOdd a e (ρ i) k) (X^(2*k.val+1))) ∧
    (∀ R : ℝ, 0 < R → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ i in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
        atC (unitFactor a) (ρ i*z) ≠ 0 ∧
        ‖deriv (oddExpression a e (v i) (ρ i)) z‖ ≤ B) ∧
    ∀ (α : ℂ) (z w : ℕ → ℂ), Track a e ρ v z α → Track a e ρ v w (-α) →
      IsBigO atTop (fun i => z i + w i) (fun i => (ρ i)^(order a e)) →
      let f := fun i => oddExpression a e (v i) (ρ i)
      IsLittleO atTop (fun i => f i (z i) - f i (-z i)) (fun i => (ρ i)^(2*r a+1)) ∧
      Tendsto (fun i => (z i)^(2*r a+1) * atC (hSharp e (v i).core) (ρ i * z i) /
        atC (unitFactor a) (ρ i * z i)) atTop
        (𝓝 (Complex.ofReal ((hSharp e l.core).eval 0 / μ a) * α^(2*r a+1)))

def OddInterpolation : Prop :=
  ∀ (a : ℕ) (e : Grades) (l : FiniteData) (ρ : ℕ → ℝ) (v : ℕ → Chart)
    (α : Fin (e.ℓ+1) → ℂ) (z w : Fin (e.ℓ+1) → ℕ → ℂ),
    1 ≤ a → e.ok a → l.ok a e → l.rigid a e →
    Tendsto ρ atTop (𝓝[>] 0) → coreLimit e (fun i => (v i).core) l.core →
    (∀ᶠ i in atTop, (v i).core.ok e) →
    (∀ i, α i ≠ 0) → Function.Injective (fun i => (α i)^2) →
    (∀ i, Track a e ρ v (z i) (α i) ∧ Track a e ρ v (w i) (-α i) ∧
      IsBigO atTop (fun n => z i n + w i n) (fun n => (ρ n)^(order a e))) →
    let H₀ := (hSharp e l.core).eval 0 / μ a
    H₀ ≠ 0 ∧
    (∃ B : ℕ → Fin e.ℓ → ℝ,
      (∀ᶠ n in atTop,
        let Y := dilate (ρ n) ((v n).core.barY e a (-1))
        C (1/2 : ℝ) * (Y - negArg Y) = ∑ i, C (B n i) * scaledOdd a e (ρ n) i) ∧
      ∀ i, IsBigO atTop (fun n => B n i) (fun n => (ρ n)^(2*r a+1))) ∧
    ∃ b : Fin e.ℓ → ℂ, ∀ i,
      (∑ k, b k * (α i)^(2*k.val+1)) = -H₀ * (α i)^(2*r a+1)

def AlternantTest : Prop :=
  ∀ (a : ℕ) (e : Grades) (α : Fin (e.ℓ+1) → ℂ) (H : ℝ),
    (∀ i, α i ≠ 0) → H ≠ 0 → alternant a e α ≠ 0 →
    ¬ ∃ b : Fin e.ℓ → ℂ, ∀ i,
      (∑ k, b k * (α i)^(2*k.val+1)) = -H * (α i)^(2*r a+1)

/-- The choices may be made arbitrarily close in the order ρ, λ, s.
Every chosen matrix must work before quantifying the test frame. -/
def NestedChoice : Prop :=
  ∀ (a : ℕ) (M : Moments ℝ a) (y χ : Weights a),
    1 ≤ a → Positive a M → Generic a M → Rule a M y χ →
    ∃ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ᶠ lam in 𝓝[≠] (-1 : ℝ),
      admissible a lam ∧ ∃ᶠ s in 𝓝[>] (0 : ℝ),
        (system a (nodes a y χ ρ) lam s).det ≠ 0 ∧
        rationalTest (matrix a (nodes a y χ ρ) lam s)


/-- One-sided version needed for the nested region of Appendix B. -/
def NestedAbove : Prop :=
  ∀ (a : ℕ) (M : Moments ℝ a) (y χ : Weights a),
    1 ≤ a → Positive a M → Generic a M → Rule a M y χ →
    ∃ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ᶠ lam in 𝓝[>] (-1 : ℝ),
      admissible a lam ∧ ∃ᶠ s in 𝓝[>] (0 : ℝ),
        (system a (nodes a y χ ρ) lam s).det ≠ 0 ∧
        rationalTest (matrix a (nodes a y χ ρ) lam s)

end CriticalFeedback.Reflection
