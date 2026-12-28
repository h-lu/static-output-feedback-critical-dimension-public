module

public import Support.Grades

/-! Section 8. The finite and reciprocal polynomial divisibilities. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Reflection

def r₀ {J' : ℕ} (D : Nodes J') : RF := partials D.z (fun i => D.ξ i * D.z i)

def finiteDiv (lam β : ℝ) (D Y W₀ u : RPoly) : Prop :=
  D ∣ C lam⁻¹ * u * dilate lam u * W₀ - C β * Y

def FiniteChart : Prop :=
  ∀ (a J' : ℕ) (D : Nodes J') (lam β : ℝ) (l : Leading)
    (e : Grades) (c W₀ : RPoly) (V₀ : Row) (w Z : RF),
    1 ≤ a → Valid a D → admissible a lam → l.ok a → e.ok a →
    e.b = l.b → e.ℓ = l.ℓ → common lam l.P e c V₀ W₀ →
    ScalarData a D lam l w Z β →
    let f := embed c * w
    let D₀ := Dpoly a lam l.h l.k
    let Y := Ypoly a lam l.h l.k
    let P := c * D₀ * dilate lam⁻¹ D₀
    (∃ v : RPoly, v.natDegree ≤ e.s₀ ∧
      f = embed v + partials D.z (fun i => D.ξ i * D.z i * P.eval (D.z i))) ∧
    ∃ u : RPoly, embed u = f - r₀ D * embed P ∧
      finiteDiv lam β D₀ Y W₀ u ∧
      let diff := (f * stretch lam f - embed (u * dilate lam u)) * embed W₀ /
        (scalar lam * embed D₀)
      diff = embed W₀ / scalar lam *
        (embed (c * dilate lam⁻¹ D₀) * r₀ D * stretch lam f +
          embed (u * dilate lam c * dilate lam D₀) * stretch lam (r₀ D)) ∧
      ∃ v : RPoly, Z + diff = embed v

def truncation (k : ℕ) (f : RPoly) : RPoly :=
  ∑ i ∈ Finset.range (k+1), monomial i (f.coeff i)

def reciprocal (s : ℕ) (f : RF) : RF :=
  tRF^s * f.num.eval₂ (algebraMap ℝ RF) tRF⁻¹ /
    f.denom.eval₂ (algebraMap ℝ RF) tRF⁻¹

/-- The numerator vanishes at x. Polynomial division here is exact. -/
def divided {F : Type} [Field F] (H : Polynomial F) (x : F) : Polynomial F :=
  (C (H.eval x) - H) /ₘ (X - C x)

structure Chart where
  core : Core
  u : RPoly
  π₀ : RPoly
  β : ℝ

namespace Chart
variable (v : Chart)

def scaled (a : ℕ) (e : Grades) (lam : ℝ) := C (lam^(e.M a)) * v.u
def normN (a : ℕ) (e : Grades) (lam : ℝ) := coeffNorm (v.scaled a e lam)

def bigPi (a : ℕ) (e : Grades) (y χ : Weights a) (ρ lam : ℝ) : RPoly :=
  v.π₀ + ∑ i, C (χ i) * divided (v.core.H e a lam) (ρ*y i)

def high (a : ℕ) (e : Grades) (lam : ℝ) (i : ℕ) : ℝ :=
  (v.scaled a e lam).coeff (e.s₀+i)

def HighLaw (a : ℕ) (e : Grades) (y χ : Weights a) (ρ lam : ℝ) : Prop :=
  v.u.natDegree ≤ e.s₀ + K₀ a ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ K₀ a →
    v.high a e lam i =
      ∑ ν, χ ν * (ρ*y ν)^(i-1) * (truncation (K₀ a-i) (v.core.H e a lam)).eval (ρ*y ν)

def infinityDiv (a : ℕ) (e : Grades) (y χ : Weights a) (ρ lam : ℝ) : Prop :=
  let big := v.bigPi a e y χ ρ lam
  let exponent := (e.s₀ : ℤ) - 1 - 2*(e.M a : ℤ)
  v.core.barD e a lam ∣
    C (lam^exponent) * big * dilate lam⁻¹ big * v.core.barW e - C v.β * v.core.barY e a lam

def reversal (a : ℕ) (e : Grades) (y χ : Weights a) (ρ lam : ℝ) : Prop :=
  let H := v.core.H e a lam
  let x := fun i => ρ*y i
  scalar (lam^(e.M a)) * reciprocal e.s₀ (embed v.u) =
    embed v.π₀ + ∑ i, scalar (χ i) *
      (scalar (H.eval (x i)) - (scalar (x i) / tRF)^(K₀ a) * embed H) /
        (tRF - scalar (x i))

/-- Necessary scalar data only. This predicate is meaningful at λ=−1.
There is no invocation of Construction 7.3 at that parameter. -/
def ok (a : ℕ) (e : Grades) (y χ : Weights a) (ρ lam : ℝ) : Prop :=
  v.core.ok e ∧ v.π₀.natDegree ≤ e.s₀ ∧
  finiteDiv lam v.β (v.core.D a lam) (v.core.Y a lam) v.core.w v.u ∧
  v.infinityDiv a e y χ ρ lam ∧ v.reversal a e y χ ρ lam ∧ v.HighLaw a e y χ ρ lam

end Chart

/-- Normalization acts separately on C, W₀ and (h,k). The three scalings
for the other scalar quantities are fixed by the two equations. -/
def ReciprocalChart : Prop :=
  ∀ (a : ℕ) (M : Moments ℝ a) (y χ : Weights a) (ρ lam β : ℝ) (l : Leading)
    (e : Grades) (c W₀ : RPoly) (V₀ : Row) (w Z : RF),
    1 ≤ a → Rule a M y χ → 0 < ρ → admissible a lam → l.ok a → e.ok a →
    e.b = l.b → e.ℓ = l.ℓ → common lam l.P e c V₀ W₀ →
    ScalarData a (nodes a y χ ρ) lam l w Z β →
    ∃ (v : Chart) (c₁ c₂ c₃ : ℝ), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧
      v.core = ⟨C c₃*l.h, C c₃*l.k, C c₁*c, C c₂*W₀⟩ ∧
      v.β = c₁^2*c₂*c₃^3*β ∧ v.ok a e y χ ρ lam ∧
      let f := scalar (c₁*c₃^2) * embed c * w
      let D := v.core.D a lam
      let x := fun i => ρ*y i
      let H := v.core.H e a lam
      embed v.u = f - r₀ (nodes a y χ ρ) * embed (v.core.c * D * dilate lam⁻¹ D) ∧
      f * stretch lam f * embed v.core.w / scalar lam =
        scalar v.β * embed (v.core.Y a lam) - scalar (c₁^2*c₂*c₃^3)*Z*embed D ∧
      scalar (lam^(e.M a)) * reciprocal e.s₀ f =
        embed v.π₀ + partials x (fun i => χ i * H.eval (x i))

end CriticalFeedback.Reflection
