module

public import Support.Radius

/-! # The rational matrix without complex base points, Appendix A.7 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Box

def mix {m p : ℕ} (W₀ : Mat RPoly m (m+p)) (τ : ℝ) :=
  C (1-τ) • W₀ + C τ • Bridge.oscillator m p

def complexMix {m p : ℕ} (W₀ : Mat RPoly m (m+p)) (τ : ℂ) :=
  C (1-τ) • Degree.complexRows W₀ + C τ • Degree.complexRows (Bridge.oscillator m p)

def BadParameters : Prop :=
  ∀ (m p : ℕ) (W₀ : Mat RPoly m (m+p)), 2 ≤ m → 2 ≤ p → Normalized W₀ →
    let B := {τ : ℂ | ¬ BaseFree (complexMix W₀ τ)}
    B.Finite ∧ 1 ∉ B ∧ ∀ τ : ℝ, complexMix W₀ τ = Degree.complexRows (mix W₀ τ)

abbrev CVars (m p : ℕ) := Bool × Effective.Entries (m+p) m

def cmatrix {m p : ℕ} (x : CVars m p → ℝ) : BasisMat ℂ m p :=
  Matrix.of fun i j => (x (false,i,j) : ℂ) + Complex.I * (x (true,i,j) : ℂ)

def mixCost {m p : ℕ} (W₀ : Mat RPoly m (m+p)) (a : ℕ) (τ : ℝ) (x : CVars m p → ℝ) :=
  let Y : BasisMat ℂ m p := cmatrix (m := m) (p := p) x
  let f := planeDet (Degree.complexRows (C ((a:ℝ)^2) • mix W₀ τ)) Y
  (∑ i, ∑ j, Complex.normSq ((Yᴴ * Y - 1 : Mat ℂ m m) i j)) +
    ∑ j ∈ Finset.range (m*p+1), Complex.normSq (f.coeff j)

def ComplexCertificate : Prop :=
  ∀ (m p C₀ a : ℕ) (W₀ : Mat RPoly m (m+p)), 2 ≤ m → 2 ≤ p →
    Normalized W₀ → 0 < a → a ≤ 2^C₁ m p C₀ →
    sizeBound (a^2) (C₂ m p C₀) (realization W₀) →
    Fintype.card (CVars m p) = 2*m*(m+p) ∧ E'' m p C₀ < (E' m p C₀)^2 ∧
    ∃ P : Effective.ZPoly (Fin 1 ⊕ CVars m p),
      (∀ τ x, Effective.cost P τ x = mixCost W₀ a (τ 0) x) ∧
      Effective.Fits P (4*m) (4*m+2) (b m p C₀) ∧
      Effective.yDegree P ≤ 2*m ∧ Effective.parameterDegree P ≤ 2*m ∧
      Effective.height P ≤ m^2*(4*(m+p)+1)^2 + 2^(2*C₃ m p C₀) ∧
      (∀ τ ∈ Set.Icc (0:ℝ) 1,
        Effective.success P (fun _ => τ) ↔ BaseFree (Degree.complexRows (mix W₀ τ))) ∧
      ∀ τ ∈ Set.Ioc (0:ℝ) 1, ¬ BaseFree (Degree.complexRows (mix W₀ τ)) →
        Effective.dyadic (E'' m p C₀) < τ

def mixingTime (m p C₀ : ℕ) := Effective.dyadic ((ζ m p C₀)^2)

def MixWitness : Prop :=
  ∀ (m p : ℕ) (V : Mat RF m (m+p)) (k : ℤ), 2 ≤ m → 2 ≤ p →
    rationalRows V → Bridge.Missing k V → ∀ σ, pivotOK V k σ →
    let f := lam V k σ
    let G := Z V k σ
    ∀ a C₀, clears f G a C₀ →
    let W₀ := W f G
    let U := mix W₀ (mixingTime m p C₀)
    let T := U.map (reflect p)
    Normalized U ∧ realization U ∈ entryBox (realization W₀) (radius m p C₀) ∧
    BaseFree (Degree.complexRows U) ∧ ratMatrix T ∧ entriesLE p T ∧
    atPoint T 0 = beside (1 : Mat ℝ m m) (0 : Mat ℝ m p) ∧ Bridge.Witness T

def dualSystem {m p : ℕ} (V : Mat RPoly m (m+p)) (Y : Mat RPoly (m+p) p) : Prop :=
  entriesLE m Y ∧ V * Y = 0 ∧
  (atPoint Y 0).submatrix (Fin.natAdd m) id = 1

def transposeRows {m p : ℕ} (Y : Mat RPoly (m+p) p) : Mat RPoly p (p+m) :=
  Yᵀ.submatrix id (finCongr (Nat.add_comm p m))

def ExchangeWitness : Prop :=
  ∀ (m p : ℕ) (V : Mat RPoly m (m+p)), 2 ≤ m → 2 ≤ p →
    entriesLE p V → atPoint V 0 = beside (1 : Mat ℝ m m) (0 : Mat ℝ m p) →
    ratMatrix V → Bridge.Witness V →
      m*(m+p+1)+p = (m+p)*(m+1) ∧
      (∃! Y, dualSystem V Y) ∧
      ∀ Y, dualSystem V Y →
        let T := transposeRows (m := m) Y
        ratMatrix T ∧ Bridge.Witness T ∧
        (∀ X₀ : BasisMat ℝ p m, Frame X₀ →
          ∃ (X₁ : BasisMat ℝ m p) (c : ℝ), Frame X₁ ∧ c ≠ 0 ∧
            spanCols X₁ = LinearMap.ker
              (X₀.submatrix (finCongr (Nat.add_comm m p)) id)ᵀ.toLin' ∧
            planeDet T X₀ = C c * planeDet V X₁) ∧
        ∀ X₀ : BasisMat ℂ p m, Frame X₀ →
          ∃ (X₁ : BasisMat ℂ m p) (c : ℂ), Frame X₁ ∧ c ≠ 0 ∧
            spanCols X₁ = LinearMap.ker
              (X₀.submatrix (finCongr (Nat.add_comm m p)) id)ᵀ.toLin' ∧
            planeDet (Degree.complexRows T) X₀ = C c * planeDet (Degree.complexRows V) X₁

end CriticalFeedback.Box
