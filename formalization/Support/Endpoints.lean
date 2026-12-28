module

public import Support.Symbols

/-! # Endpoint evaluations, derivative induction and the two nonzero scales, §12 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

def Values.R {s : Lists} (v : Values s) := part 0 v.U
def Values.S {s : Lists} (v : Values s) := part 1 v.U
def Values.Astar {s : Lists} (v : Values s) := deriv v.rows.A (nA s)
def Values.Bstar {s : Lists} (v : Values s) := deriv v.rows.B (nB s)
def Values.Cstar {s : Lists} (v : Values s) := deriv v.rows.C (nC s)
def Values.Dstar {s : Lists} (v : Values s) := deriv v.rows.D (nD s)
def Values.Cprev {s : Lists} (v : Values s) := deriv v.rows.C (nC s-1)
def Values.Dprev {s : Lists} (v : Values s) := deriv v.rows.D (nD s-1)

def atRow {s : Lists} (v : Values s) (Y : Vec s.n) (n : ℕ) : Prop :=
  (Y = v.rows.A ∧ n = nA s) ∨ (Y = v.rows.B ∧ n = nB s) ∨
  (Y = v.rows.C ∧ n = nC s) ∨ (Y = v.rows.D ∧ n = nD s)

def TwoForms : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ u z, second d γ u z →
    let v := z.v
    scaleM (C (-2)) (wedge v.R v.S) =
      scaleM (E d) z.J₀ + scaleM (X^(lam d)*Q d) z.W₀ ∧
    variation v.R v.S =
      scaleM (E d) z.J₁ + scaleM (Q d) z.W₁ + scaleM (C γ * K d) z.J₀ +
        scaleM (C γ) (mpart 1 (scaleM (dotW d * X^(lam d)) (sqM z.W₀)))

def Endpoints : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ u z, second d γ u z →
    let s := layout d
    let v := z.v
    isometry v.U ∧ gradeV s.H v.R ∧ gradeV s.H' v.S ∧ rowGrades d v.rows ∧
    (∀ Y n, atRow v Y n → kills v.R v.S Y n) ∧
    applyV v.U (sqV v.Astar) = C v.α * sqSub (E d) ∧
    applyV v.U (sqV v.Bstar) = X * C v.α * sqSub (E d) ∧
    applyV v.U (sqV v.Cstar + scaleV X (sqV v.Dstar)) = C v.β * X^(lam d) * sqSub (Q d) ∧
    (u = true → (v.rows.A ≠ 0 ∨ v.rows.B ≠ 0) ∧ (v.rows.C ≠ 0 ∨ v.rows.D ≠ 0))

def tested (d : Size) (z : SecondData (layout d)) (Y : Vec (layout d).n)
    (n : ℕ) (j₀ w₀ : ℤ) : Prop :=
  ∀ j : ℕ, n ≤ j →
    let T := deriv Y j
    let value := fun (A : Form (layout d).n) (π : ℕ) =>
      X^π * sqSub (test A T (deriv T 1))
    let k := 2*(ell d:ℤ) - 4*((j:ℤ)-n)
    grade (k+j₀) (value z.J₀ 0) ∧ grade (k+j₀) (value z.J₁ 1) ∧
    grade (k+w₀) (value z.W₀ (lam d)) ∧ grade (k+w₀) (value z.W₁ (1-lam d))

def TestDegrees : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ u z, second d γ u z →
    let s := layout d
    let Y := z.v.rows
    let l := (lam d : ℤ)
    tested d z Y.A (nA s) (-3) (-6+l) ∧ tested d z Y.B (nB s) (-1) (-4+l) ∧
    tested d z Y.C (nC s) (-3-2*l) (-2-l) ∧ tested d z Y.D (nD s) (-5-2*l) (-4-l)

def DerivativeInduction : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ u z, second d γ u z →
    let v := z.v
    ∀ Y n, atRow v Y n →
      (∀ j, n ≤ j → kills v.R v.S Y (j+1) →
        let T := deriv Y j
        let T' := deriv T 1
        test z.J₀ T T' = 0 ∧ test z.W₀ T T' = 0 ∧
        (∀ w, nodes d w → momentAt d w (applyV v.R T'^2 - X * applyV v.S T'^2) = 0) ∧
        kills v.R v.S Y (j+2)) ∧
      (kills v.R v.S Y (n+1) → Y = 0)

def ShiftedSymbol : Prop :=
  ∀ d : Size, d.valid → d.moving →
    let s := layout d
    (plus s.f).Monic ∧ (plus s.f).natDegree = s.f ∧ (plus s.f).coeff 0 = 0 ∧
    ∀ (q : ℝ) (x : Sample s), validQ q → sampleAt s q x →
      let V := action q (plus s.f) x.rows.F
      insertV (MW s q x) V = 0 ∧
      applyV (covector s q x) V = C x.α * X^s.f * x.J

def columns (d : Size) (v : Values (layout d)) (b c e : RPoly) : Prop :=
  let l := (ell d:ℤ)
  grade (l-1) b ∧ grade (l-lam d) c ∧ grade (l-1-lam d) e ∧
  if d.e = 1 then
    applyV v.R v.Cstar = -(X*e) ∧ applyV v.S v.Cstar = c ∧
    applyV v.R v.Dstar = b ∧ applyV v.S v.Dstar = e ∧ b+c = C v.β * Q d
  else
    applyV v.R v.Cstar = c ∧ applyV v.S v.Cstar = -e ∧
    applyV v.R v.Dstar = e ∧ applyV v.S v.Dstar = b ∧ c+X*b = C v.β * Q d

def SurvivingScales : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ z, second d γ true z →
    z.v.α ≠ 0 ∧ z.W₀ = 0 ∧ (∃ b c e, columns d z.v b c e) ∧ z.v.β ≠ 0

/-- Change actual approximants, leaving the covector and forms unchanged. -/
def Rescale : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ z, second d γ true z →
    ∃ y, second d γ false y ∧ y.v.α = 1 ∧ y.v.β = 1 ∧
      y.v.U = z.v.U ∧ y.J₀ = z.J₀ ∧ y.W₀ = z.W₀ ∧ y.J₁ = z.J₁ ∧ y.W₁ = z.W₁ ∧
      y.v.rows.A = scaleV (C z.v.α⁻¹) z.v.rows.A ∧
      y.v.rows.B = scaleV (C z.v.α⁻¹) z.v.rows.B ∧
      y.v.rows.C = scaleV (C z.v.β⁻¹) z.v.rows.C ∧
      y.v.rows.D = scaleV (C z.v.β⁻¹) z.v.rows.D

def ReducedForms : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ z, second d γ false z →
    let v := z.v
    v.α = 1 ∧ v.β = 1 ∧ z.W₀ = 0 ∧ (∃ b c e, columns d v b c e) ∧
    scaleM (E d) z.J₀ = scaleM (C (-2)) (wedge v.R v.S) ∧
    variation v.R v.S = scaleM (E d) z.J₁ + scaleM (Q d) z.W₁ + scaleM (C γ*K d) z.J₀ ∧
    applyV v.R v.Astar = E d ∧ applyV v.S v.Bstar = E d ∧
    applyV v.S v.Astar = 0 ∧ applyV v.R v.Bstar = 0 ∧
    insertV z.J₀ v.Astar = scaleV (C (-2)) v.S ∧ insertV z.J₀ v.Bstar = scaleV (C 2) v.R

end CriticalFeedback.Dilation.Move
