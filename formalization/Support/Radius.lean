module

public import Support.BoxLinear

/-! # Rational open boxes in the full plant space, Appendix A.6 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Box

def b (m p C₀ : ℕ) := 4*C₃ m p C₀ + log₂ (m^2*(m+p+1)^2+4)
def E' (m p C₀ : ℕ) :=
  Effective.exponent (m*(m+p)) (4*m) (4*m+2) (b m p C₀)
def E'' (m p C₀ : ℕ) :=
  Effective.exponent (2*m*(m+p)) (4*m) (4*m+2) (b m p C₀)
def ζ (m p C₀ : ℕ) := E' m p C₀ + 2*C₃ m p C₀ + 2
def ρ (m p C₀ : ℕ) := Effective.dyadic (E' m p C₀ + C₃ m p C₀)
def radius (m p C₀ : ℕ) := Effective.dyadic (ζ m p C₀)
def R (m p C₀ : ℕ) := (2:ℝ)^(ζ m p C₀+m*p)

def entryBox {m p : ℕ} (S : Plant m p) (r : ℝ) : Set (Plant m p) :=
  {T | (∀ i j, |T.1 i j - S.1 i j| < r) ∧
       (∀ i j, |T.2.1 i j - S.2.1 i j| < r) ∧
       (∀ i j, |T.2.2 i j - S.2.2 i j| < r)}

def l₁ (n : ℕ) (f : RPoly) := ∑ i ∈ Finset.range n, |f.coeff (i+1)|

def perturb {m p : ℕ} (Δ : Degree.PlantCoord m p → ℝ) : Plant m p :=
  (Matrix.of fun i j => Δ (.inl (i,j)), Matrix.of fun i j => Δ (.inr (.inl (i,j))),
    Matrix.of fun i j => Δ (.inr (.inr (i,j))))

abbrev Variables (m p : ℕ) :=
  Unit ⊕ Degree.PlantCoord m p ⊕ Effective.Entries (m+p) m

def IntegralDeterminant : Prop :=
  ∀ (m p C₀ a : ℕ) (S : Plant m p), 2 ≤ m → 2 ≤ p → 0 < a → a ≤ 2^C₁ m p C₀ →
    sizeBound (a^2) (C₂ m p C₀) S →
    let k := a^(2*(m*p+m))
    k < 2^C₃ m p C₀ ∧
    ∃ P : Effective.ZPoly (Variables m p),
      Effective.height P < 2^C₃ m p C₀ ∧
      ∀ (s : ℝ) Δ y, Effective.evaluate P (Sum.elim (fun _ => s) (Sum.elim Δ y)) =
        (k : ℝ) * (extended (S + perturb Δ) (Effective.frameOf y)).eval s

def LowerCertificate : Prop :=
  ∀ (m p C₀ a : ℕ) (S : Plant m p), 2 ≤ m → 2 ≤ p → 0 < a → a ≤ 2^C₁ m p C₀ →
    sizeBound (a^2) (C₂ m p C₀) S →
    (∀ Y : BasisMat ℝ m p, Frame Y → 0 < (extended S Y).natDegree) →
    (∃ P : Effective.ZPoly (Fin 1 ⊕ Effective.Entries (m+p) m),
      Effective.Fits P (4*m) (4*m+2) (b m p C₀) ∧
      ∀ z y, let Y := Effective.frameOf y
             let f := extended S Y
             let k := (a:ℝ)^(2*(m*p+m))
             Effective.cost P z y = Effective.defect Y +
               ((∑ j ∈ Finset.range (m*p), (k * f.coeff (j+1))^2) - z 0)^2) ∧
    ∀ Y ∈ stiefel m (m+p), ρ m p C₀ < l₁ (m*p) (extended S Y)

def BoxBounds : Prop :=
  ∀ (m p C₀ a : ℕ) (S : Plant m p), 2 ≤ m → 2 ≤ p → 0 < a → a ≤ 2^C₁ m p C₀ →
    sizeBound (a^2) (C₂ m p C₀) S →
    (∀ Y : BasisMat ℝ m p, Frame Y → 0 < (extended S Y).natDegree) →
    let U := entryBox S (radius m p C₀)
    let L := (2:ℝ)^C₃ m p C₀
    let r := R m p C₀
    S ∈ U ∧ IsOpen U ∧ 0 < r ∧ L*((1+1/r)^(m*p)-1) < ρ m p C₀/4 ∧
    ∀ T ∈ U,
      (∀ Y ∈ stiefel m (m+p),
        Effective.normOne (extended T Y - extended S Y) ≤ ρ m p C₀/4 ∧
        ρ m p C₀/2 ≤ l₁ (m*p) (extended T Y) ∧ |(extended T Y).coeff 0| ≤ L ∧
        HasDiskRoot r (extended T Y)) ∧
      ∀ K : Gain m p, ∃ z ∈ complexSpectrum (closedLoop T K), ‖z‖ ≤ r

def ratPlant {m p : ℕ} (S : Plant m p) : Prop :=
  (∀ i j, ∃ x : ℚ, S.1 i j = x) ∧ (∀ i j, ∃ x : ℚ, S.2.1 i j = x) ∧
  (∀ i j, ∃ x : ℚ, S.2.2 i j = x)

def shiftedBox {m p : ℕ} (S : Plant m p) (C₀ : ℕ) (M : ℝ) :=
  translate (R m p C₀ + (⌈M⌉ : ℤ) + 1) S

def ExplicitMargin : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p), 2 ≤ m → 2 ≤ p →
    ∀ (V : Mat RF m (m+p)) (k : ℤ), rationalRows V → Bridge.Missing k V →
    ∀ σ, pivotOK V k σ →
    let f := lam V k σ
    let G := Z V k σ
    ∀ a C₀, clears f G a C₀ →
    let S := realization (W f G)
    ∀ M : ℝ, 0 < M →
      let T := shiftedBox S C₀ M
      let U := entryBox T (radius m p C₀)
      ratPlant T ∧ T ∈ U ∧ IsOpen U ∧
      (∀ U' ∈ U, ∀ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop U' K) > M) ∧
      swapPlant '' U = entryBox (swapPlant T) (radius m p C₀)

end CriticalFeedback.Box
