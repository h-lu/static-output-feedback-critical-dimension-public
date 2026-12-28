module

public import Support.Scale

/-! # The divided deleted form and the extra covector, §15.1 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

def dividedMW {s : Lists} (q : ℝ) (a : FirstData s) :=
  scaleM (C (δ q)⁻¹) a.MW

def fullLimit (d : Size) (γ : ℝ) (z : SecondData (layout d)) (M : Form (layout d).n) : Prop :=
  ∃ q a, along d γ false q a z ∧
    mlim (layout d).w₀ (fun i => dividedMW (q i) (a i)) M

/-- This bound is along a fixed-γ sequence, after the first limit. -/
def FullDivided : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ q a z, along d γ false q a z →
    (∃ B : ℝ, 0 < B ∧ ∀ j, normM (dividedMW (q j) (a j)) ≤ B) ∧
    ∃ (ψ : ℕ → ℕ) (M : Form (layout d).n), StrictMono ψ ∧
      mlim (layout d).w₀ (fun i => dividedMW (q (ψ i)) (a (ψ i))) M ∧
      fullLimit d γ z M

def ShiftEvaluation : Prop :=
  ∀ d : Size, d.valid → d.moving →
    let s := layout d
    ∀ (q : ℝ) (x : Sample s), validQ q → sampleAt s q x → x.β = 1 →
      let U := covector s q x
      let V := action q (C (δ q) * plus s.g) x.rows.G
      applyV (dil q U) V = 0 ∧ insertV (MJ s q x) V = 0 ∧
      applyV U V = C (δ q) * X^s.g * x.W ∧
      insertV (scaleM (C (δ q)⁻¹) (MW s q x)) V = scaleV (X^(s.g-1)) (dil q U)

def annihilates {n : ℕ} (M : Form n) (Y : Vec n) (k : ℕ) : Prop :=
  ∀ j < k, insertV M (sqV (deriv Y j)) = 0

def Insertion : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ z M, fullLimit d γ z M →
    let v := z.v
    let s := layout d
    let T := sqV v.R - scaleV X (sqV v.S)
    mpart (1-lam d) M = z.W₁ ∧
    insertV M (sqV v.Bstar + scaleV X (sqV v.Astar)) = 0 ∧
    insertV M (sqV v.Dprev) = T ∧
    (2 ≤ s.g → insertV M (sqV v.Cprev) = scaleV X T) ∧
    annihilates M v.rows.A (nA s) ∧ annihilates M v.rows.B (nB s) ∧
    annihilates M v.rows.C (nC s-1) ∧ annihilates M v.rows.D (nD s-1)

def Z₀ (d : Size) (z : SecondData (layout d)) : Vec (layout d).n :=
  fun i => insertV z.W₁ z.v.Bstar i /ₘ X^(lam d)

def zGrade (d : Size) : ℤ :=
  if d.e = 1 then (ell d:ℤ)-xDef d-2 else (ell d:ℤ)-yDef d-1

def DeletedCovector : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ z, second d γ false z →
    let v := z.v
    let s := layout d
    let Z := Z₀ d z
    let l := (ell d:ℤ)
    scaleV (X^(lam d)) Z = insertV z.W₁ v.Bstar ∧
    gradeV (zGrade d) Z ∧ grade (l-3) (applyV Z (deriv v.Bstar 1)) ∧
    (d.typeO → 2 ≤ s.g ∧ applyV Z v.Cprev = E d ∧
      (∀ i < nD s, applyV Z (deriv v.rows.D i) = 0) ∧ grade (l-3) (applyV Z v.Dstar)) ∧
    (d.e = 0 → applyV Z v.Dprev = E d ∧
      (∀ i < nC s, applyV Z (deriv v.rows.C i) = 0) ∧
      grade (l-yDef d-1+xDef d) (applyV Z v.Cstar))

end CriticalFeedback.Dilation.Move
