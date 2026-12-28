module

public import Support.Bounds

/-! # Interpolation and the exact relative scale, §14 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

def combined (d : Size) (γ : ℝ) (z : SecondData (layout d)) :=
  scaleM (weightP d) z.W₁ + scaleM (C (κ d*γ)) z.J₀

def equalOdd (d : Size) : Prop := d.typeO ∧ d.a = d.b

def rho (d : Size) (z : SecondData (layout d)) :=
  constV (vCoeff z.v.R (ell d))

def leadingForm (d : Size) (z : SecondData (layout d)) : Form (layout d).n :=
  z.W₁.map (fun p => C (p.coeff (ell d-1)))

def CombinedBound : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      let T := combined d γ z
      gradeM ((ell d:ℤ)-xDef d-yDef d) z.J₀ ∧
      gradeM ((ell d:ℤ)-xDef d-yDef d-1+lam d) z.W₁ ∧
      (¬ equalOdd d → gradeM ((ell d:ℤ)-1) T ∧ normM T ≤ B ∧
        |γ| * Real.sqrt (∑ i, ((z.v.S i).eval (starNode d))^2) ≤ B) ∧
      (equalOdd d → gradeM ((ell d:ℤ)-1) (T - scaleM (E d) (leadingForm d z)) ∧
        normM (T - scaleM (E d) (leadingForm d z)) ≤ B)

def LeadingException : Prop :=
  ∀ d : Size, d.valid → equalOdd d → ∀ γ z, second d γ false z →
    let ρ := rho d z
    let T := leadingForm d z
    ρ ≠ 0 ∧ wedgeZero ρ T ∧ applyV ρ z.v.Cstar = 0 ∧ applyV ρ z.v.Dstar = 0 ∧
    ∀ Y Z, applyV ρ Y = 0 → applyV ρ Z = 0 → test T Y Z = 0

/-- The off-node estimate at −4 needs a strictly smaller factor than 1. -/
def EqualEstimate : Prop :=
  ∀ d : Size, d.valid → equalOdd d →
    ∃ B m₀ a : ℝ, 0 < B ∧ 0 < m₀ ∧ 0 ≤ a ∧ a < 1 ∧
      ∀ γ z, second d γ false z → ∀ b c e, columns d z.v b c e →
        let b₀ := b.eval (-4)
        let c₀ := c.eval (-4)
        let e₀ := e.eval (-4)
        |γ| * |b₀*c₀ - 4*e₀^2| ≤ B * normV z.v.S ∧
        4*e₀^2 ≤ a * (b₀*c₀) ∧ m₀ ≤ |b₀|

def OutsideNodes : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      ∀ b c e, columns d z.v b c e →
      let small := if d.e = 1 then c else b
      coeffNorm small ≤ B * |small.eval (starNode d)| ∧
      |γ| * coeffNorm small ≤ B * normV z.v.S

def NodeControl : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B M : ℝ, 0 < B ∧ 0 < M ∧
      ∀ γ z, M ≤ |γ| → second d γ false z →
        ∀ b c e, columns d z.v b c e → ∀ w, nodes d w → ∀ i,
          let t := w i
          let R := z.v.R
          let S := z.v.S
          if d.e = 1 then
            b.eval t ≠ 0 ∧ (e.eval t)^2 ≤ B * |c.eval t| ∧
            ∀ j, (S j).eval t = e.eval t / b.eval t * (R j).eval t
          else
            c.eval t ≠ 0 ∧ (e.eval t)^2 ≤ B * |b.eval t| ∧
            ∀ j, (S j).eval t = -(e.eval t / c.eval t) * (R j).eval t

/-- Both sides of (14.6) with constants outside the entire family of
second limits. Only W₁ is required to be uniformly bounded here. -/
def SharpScale : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ a b M : ℝ, 0 < a ∧ 0 < b ∧ 0 < M ∧
      ∀ γ z, M ≤ |γ| → second d γ false z →
        (a ≤ |γ| * normV z.v.S ∧ |γ| * normV z.v.S ≤ b) ∧
        (a * |γ| ≤ normV z.v.rows.B ∧ normV z.v.rows.B ≤ b * |γ|) ∧
        |γ| * normM z.J₀ ≤ b ∧ normM z.W₁ ≤ b

end CriticalFeedback.Dilation.Move
