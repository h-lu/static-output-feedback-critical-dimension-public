module

public import Support.Insertion

/-! # Last limit, two moments and the additional coefficient at infinity, §15 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

/-- R, Ŝ, B̂, the two rows in their own scales, and Z. -/
structure LastData (s : Lists) where
  R : Vec s.n
  S : Vec s.n
  B : Vec s.n
  C : Vec s.n
  D : Vec s.n
  Z : Vec s.n

def LastData.Bstar {s : Lists} (z : LastData s) := deriv z.B (nB s)
def LastData.Bnext {s : Lists} (z : LastData s) := deriv z.B (nB s+1)

def Y₀ (d : Size) (z : LastData (layout d)) :=
  if d.e = 1 then deriv z.D (nD (layout d)) else deriv z.C (nC (layout d))

def previous (d : Size) (z : LastData (layout d)) :=
  if d.e = 1 then deriv z.C (nC (layout d)-1) else deriv z.D (nD (layout d)-1)

def lastAlong (d : Size) (γ : ℕ → ℝ) (a : ℕ → SecondData (layout d))
    (z : LastData (layout d)) : Prop :=
  let s := layout d
  Tendsto (fun i => |γ i|) atTop atTop ∧
  (∀ i, γ i ≠ 0 ∧ second d (γ i) false (a i)) ∧
  vlim s.H (fun i => (a i).v.R) z.R ∧
  vlim s.H' (fun i => scaleV (C (γ i)) (a i).v.S) z.S ∧
  vlim s.dF (fun i => scaleV (C (γ i)⁻¹) (a i).v.rows.B) z.B ∧
  vlim s.dG (fun i => scaleV (C (if d.e = 1 then γ i else 1)) (a i).v.rows.C) z.C ∧
  vlim s.dG (fun i => scaleV (C (if d.e = 1 then 1 else γ i)) (a i).v.rows.D) z.D ∧
  vlim (ell d-1) (fun i => scaleV (C (γ i)⁻¹) (Z₀ d (a i))) z.Z

def lastLimit (d : Size) (z : LastData (layout d)) : Prop := ∃ γ a, lastAlong d γ a z

def LastExtraction : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∀ (γ : ℕ → ℝ) (a : ℕ → SecondData (layout d)), Tendsto (fun i => |γ i|) atTop atTop →
      (∀ i, second d (γ i) false (a i)) →
      ∃ (φ : ℕ → ℕ) (z : LastData (layout d)), StrictMono φ ∧ lastAlong d (γ ∘ φ) (a ∘ φ) z

def LastValues : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ z, lastLimit d z →
    let s := layout d
    let l := (ell d:ℤ)
    isometry z.R ∧ gradeV s.H z.R ∧ gradeV s.H' z.S ∧
    gradeV (2*(nB s:ℤ)+yDef d) z.B ∧
    (∀ j, j ≤ nB s → applyV z.R (deriv z.B j) = 0) ∧
    applyV z.R (Y₀ d z) = Q d ∧ applyV z.R z.Bstar = 0 ∧
    applyV z.S z.Bstar = E d ∧ applyV z.Z (previous d z) = E d ∧
    z.Z ≠ 0 ∧ gradeV (zGrade d) z.Z ∧ grade (l-3) (applyV z.Z z.Bnext) ∧
    (d.typeO → grade (l-3) (applyV z.Z (Y₀ d z))) ∧
    (d.e = 0 → grade (l-yDef d-1+xDef d) (applyV z.Z (Y₀ d z)))

def atNode {n : ℕ} (Y : Vec n) (u : ℝ) : Fin n → ℝ := fun i => (Y i).eval u

def ratios (d : Size) (z : LastData (layout d)) (w b r : Fin (ell d) → ℝ) : Prop :=
  ∀ i, let t := w i
       let p := pVal d t
       atNode z.R t ≠ 0 ∧ atNode z.Z t = r i • atNode z.R t ∧
       b i = residue d (applyV z.R z.Bnext) t ∧
       b i = if d.e = 1 then 4 + t*p*(r i) else -4*t + p*(r i)

def LastNode : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ z, lastLimit d z → ∀ w, nodes d w →
    (∀ i, let t := w i
          (applyV z.R z.Bnext).eval t • atNode z.R t =
            (t^(lam d) * (Q d).eval t) • atNode z.Z t +
              (2*(K d).eval t) • atNode z.R t) ∧
    ∃ b r, ratios d z w b r

def twoMoments {k : ℕ} (w b r : Fin k → ℝ) : Prop :=
  (∑ i, b i * r i) = 0 ∧ (∑ i, w i * b i * r i) = 0

def extra (d : Size) (w b r : Fin (ell d) → ℝ) : Prop :=
  ((d.typeO ∨ Even (layout d).h) → (∑ i, pVal d (w i) * r i) = 0) ∧
  ((d.e = 0 ∧ Odd (layout d).h) → (∑ i, b i) = 0)

def ResidueMoments : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ w, nodes d w →
    ∀ f : RPoly, grade ((ell d:ℤ)-2) f →
      (∑ i, residue d f (w i)) = 0 ∧
      (grade ((ell d:ℤ)-3) f → (∑ i, w i * residue d f (w i)) = 0)

def TwoMoments : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ z, lastLimit d z →
    ∀ w b r, nodes d w → ratios d z w b r →
      (∀ i, residue d (applyV z.Z z.Bnext) (w i) = b i * r i) ∧ twoMoments w b r

def InfinityCoefficient : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ z, lastLimit d z →
    ∀ w b r, nodes d w → ratios d z w b r →
      (∀ i, residue d (applyV z.Z (Y₀ d z)) (w i) = pVal d (w i) * r i) ∧
      (d.e = 0 → Odd (layout d).h → grade ((ell d:ℤ)-2) (applyV z.R z.Bnext)) ∧
      extra d w b r

/-- A finite algebraic implication independent of existence of any frame limits. -/
def SignSums : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∀ w b r : Fin (ell d) → ℝ, nodes d w → twoMoments w b r → extra d w b r →
    (∀ i, b i = if d.e = 1 then 4 + w i * pVal d (w i) * r i
                              else -4*w i + pVal d (w i) * r i) →
    (d.typeO → (∑ i, (w i+4)*w i*pVal d (w i)*(r i)^2) = 0 ∧ r = 0) ∧
    (d.e = 0 → Even (layout d).h →
      (∑ i, (1+4*w i)*pVal d (w i)*(r i)^2) = 0 ∧ r = 0) ∧
    (d.e = 0 → Odd (layout d).h → (∑ i, (b i)^2 / w i) = 0 ∧ b = 0)

def LastInduction : Prop :=
  ∀ d : Size, d.valid → d.moving → d.e = 0 → Odd (layout d).h →
    ∀ z, lastLimit d z → ∀ w, nodes d w →
      (∀ j, nB (layout d) < j → weighted d w z.R 0 (deriv z.B j) = 0) ∧
      (∀ b r, ratios d z w b r → b = 0 →
        applyV z.R z.Bnext = 0 ∧ (∀ j, applyV z.R (deriv z.B j) = 0) ∧ z.B = 0)

def NoLastLimit : Prop :=
  ∀ d : Size, d.valid → d.moving → ¬ ∃ z, lastLimit d z

end CriticalFeedback.Dilation.Move
