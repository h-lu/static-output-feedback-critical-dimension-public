module

public import Support.Actions

/-! # Uniform estimates for the four rows, §13 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

def residue (d : Size) (f : RPoly) (w : ℝ) := f.eval w / (derivative (E d)).eval w

def ResidueControl : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      ∀ b c e, columns d z.v b c e →
      coeffNorm b + coeffNorm c + coeffNorm e ≤ B ∧
      ∀ w, nodes d w → ∀ i,
        let t := w i
        let β := residue d b t
        let χ := residue d c t
        let η := residue d e t
        if d.e = 1 then
          β*χ = -t*η^2 ∧ β+χ = pVal d t ∧ 0 ≤ β ∧ 0 ≤ χ
        else β*χ = -η^2 ∧ χ+t*β = pVal d t ∧ β ≤ 0 ∧ 0 ≤ χ

def weighted {n : ℕ} (d : Size) (w : Fin (ell d) → ℝ) (R S Y : Vec n) :=
  momentAt d w (weightP d * test (variation R S) Y (deriv Y 1))

def WeightedTests : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ z, second d γ false z →
    ∀ w, nodes d w →
    let v := z.v
    let s := layout d
    let L := weighted d w v.R v.S
    (∀ j, nA s ≤ j → L (deriv v.rows.A j) = 0) ∧
    (∀ j, nD s ≤ j → L (deriv v.rows.D j) = 0) ∧
    (∀ j, nB s < j → L (deriv v.rows.B j) = 0) ∧
    (∀ j, nC s < j → L (deriv v.rows.C j) = 0) ∧
    momentAt d w (test (variation v.R v.S) v.Bstar (deriv v.Bstar 1)) =
      2*γ * momentAt d w (K d * applyV v.R (deriv v.Bstar 1)) ∧
    L v.Cstar = (weightP d).coeff 1 *
      (test z.W₁ v.Cstar (deriv v.Cstar 1)).coeff (ell d-2)

def jBase (s : Lists) := s.dG-s.g
def jIndex (s : Lists) (ω : ℕ) (i : Fin (s.g+1)) :=
  if i.val = 0 then jBase s-ω else jBase s+i.val
def vander (s : Lists) (q : ℝ) : Mat ℝ s.g s.g :=
  Matrix.of fun i j => q^(i.val*(jBase s+1+j.val))

def tailMatrix (s : Lists) (q : ℝ) (ω : ℕ) : Mat ℝ (s.g+1) (s.g+1) :=
  Matrix.of fun i j =>
    let k := jIndex s ω j
    if i.val+1 < s.g then q^((i.val+1)*k)
    else if k%2 = s.g%2 then
      ((k/2).descFactorial (nC s + (i.val+1-s.g)) : ℝ)
    else 0

def upperSum (s : Lists) := ∑ i ∈ Finset.range s.f, (s.dF-i)

def tailTerm (s : Lists) (q : ℝ) (x : Sample s) (ω : ℕ) : ℝ :=
  let g := constV (vCoeff x.rows.G (jBase s-ω))
  q^(upperSum s-1+ω) * (tailMatrix s q ω).det / (vander s q).det *
    (applyV (covector s q x) g).coeff (s.h-1+ω)

/-- The exponent 2s−1 in (13.5) is signed, even in the endpoint g=1. -/
def BoundaryExpansion : Prop :=
  ∀ d : Size, d.valid → d.moving →
    let s := layout d
    ∀ (q : ℝ) (x : Sample s), validQ q → sampleAt s q x → x.α = 1 → x.β = 1 →
      let Y := deriv (rowTable s q x).C (nC s)
      let a₀ : ℝ := 2^(nC s) * (-2)^(s.g%2)
      (vander s q).det ≠ 0 ∧
      (test (MW s q x) (sqV Y) (sqV (deriv Y 1))).coeff (d.L-4) / δ q =
        sign s.g / q^s.pow * a₀^2 * δ q^(2*(nC s:ℤ)-1) *
          (tailTerm s q x 0 + tailTerm s q x 1)

def sameParityPairs {n : ℕ} (a : Fin n → ℕ) (I : Finset (Fin n)) :=
  Nat.choose (I.filter (fun i => a i % 2 = 0)).card 2 +
  Nat.choose (I.filter (fun i => a i % 2 = 1)).card 2

def VandermondeOrders : Prop :=
  ∀ d : Size, d.valid → d.moving →
    let s := layout d
    (Odd s.g → Odd (jBase s)) ∧
    (s.g = 1 → ∀ (q : ℝ) (ω : ℕ), ω ≤ 1 → (tailMatrix s q ω).det = 0) ∧
    ∀ ω : ℕ, ω ≤ 1 →
      let A := jIndex s ω
      ∀ i j, i ≠ j → A i % 2 = s.g%2 → A j % 2 = s.g%2 →
        let h := sameParityPairs A ((Finset.univ.erase i).erase j)
        let k := sameParityPairs (fun i : Fin s.g => jBase s+1+i.val) Finset.univ
        (h:ℤ) - k = (if jBase s % 2 = s.g%2 then
                        if ω = 0 then 1 else 3 + (s.g%2 : ℕ)
                      else if ω = 0 then 3 else 1 : ℤ) - nC s

/-- Lemma 13.1. The coefficient is linear in the size of C, with the extra
odd-covector factor in type O. -/
def BoundaryBound : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      |(test z.W₁ z.v.Cstar (deriv z.v.Cstar 1)).coeff (ell d-2)| ≤
        B * normV z.v.rows.C * normV z.v.S^(lam d)

def RowBounds : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      let v := z.v
      normV v.rows.A + normV v.rows.C + normV v.rows.D ≤ B ∧
      normV v.rows.B ≤ B * (1+|γ|) ∧
      (d.e = 1 → normV v.rows.C ≤ B * normV v.S) ∧
      (d.e = 0 → normV v.rows.D ≤ B * normV v.S)

end CriticalFeedback.Dilation.Move
