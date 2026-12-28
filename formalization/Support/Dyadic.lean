module

public import Support.Construction
public import Support.ReflectChoice

/-! # Rational parameters for the two lists, Appendix A.4 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical

namespace CriticalFeedback

def ratPoly (f : RPoly) : Prop := ∀ i, ∃ q : ℚ, f.coeff i = (q:ℝ)
def ratMatrix {r c : ℕ} (Y : Mat RPoly r c) : Prop := ∀ i j, ratPoly (Y i j)
def rationalRows {r c : ℕ} (V : Mat RF r c) : Prop :=
  ∀ i j, ∃ f g : RPoly, ratPoly f ∧ ratPoly g ∧ g ≠ 0 ∧ V i j = embed f / embed g

def asPolynomial (r : RF) := r.num /ₘ r.denom

namespace Dilation.Dyadic
open Effective

abbrev Params := Fin 3 → ℝ
abbrev Vars (d : Size) := Entries d.N d.m

def entryBound (d : Size) : ℕ :=
  d.N*(d.m+1)*2^(d.m*(d.D+1)+3*d.D+1)

def bits (d : Size) : ℕ :=
  max (2*d.m*(2*d.m*d.D+d.m+3*d.D))
    (Nat.clog 2 ((d.m.factorial * entryBound d ^ d.m)^2 + d.m^2*(d.N+1)^2))

def expBound (d : Size) := exponent (d.m*d.N) (2*d.m) (2*d.m+2) (bits d)
def τstar (d : Size) := layers (expBound d) 3
def T (τ : Params) := 1 + τ 0 * τ 1
def c (d : Size) (τ : Params) := if d.centered then 0 else τ 1 * (2+τ 0 * τ 1)
def clear (d : Size) (τ : Params) := if d.typeM then T τ ^ (d.m*d.D) else 1

def V (d : Size) (τ : Params) : Mat RF d.m d.N :=
  algebraMap ℝ RF (clear d τ) • matrix d (c d τ) (multiplier d (-(T τ))) (c d τ) (τ 2)

def scaledMinor (d : Size) (τ : Params) (I : Fin d.m → Fin d.N) :=
  Bridge.t^(d.L-d.a) * minor (V d τ) I

def responsePoly (d : Size) (τ : Params) (Y : BasisMat ℝ d.m d.p) :=
  asPolynomial (Bridge.scaled (d.L-d.a : ℕ) (V d τ) Y)

def frameCost (d : Size) (τ : Params) (y : Vars d → ℝ) : ℝ :=
  let Y := frameOf y
  defect Y + sumSq d.n (responsePoly d τ Y)

/-- F_b through F_D, then G_{b+1} through G_{D−1+e}. -/
def pivotIndex (d : Size) (i : Fin d.m) : ℕ :=
  if i.val ≤ d.a then d.b+i.val else d.D+1 + (d.b+1) + (i.val-(d.a+1))

def pivot (d : Size) (i : Fin d.m) : Fin d.N :=
  if h : pivotIndex d i < d.N then ⟨pivotIndex d i,h⟩ else Fin.castAdd d.p i

def costData (d : Size) (p : ZPoly (Fin 3 ⊕ Vars d)) (F₀ : ZPoly (Fin 3)) : Prop :=
  Fits p (2*d.m) (2*d.m+2) (bits d) ∧ parameterDegree p ≤ bits d ∧
  F₀ ≠ 0 ∧ F₀.totalDegree ≤ bits d ∧ height F₀ ≤ 2^(bits d) ∧
  ∀ τ ∈ cube (Fin 3),
    (∀ y, cost p τ y = frameCost d τ y) ∧
    (∀ Y, Bridge.scaled (d.L-d.a : ℕ) (V d τ) Y = embed (responsePoly d τ Y) ∧
      (responsePoly d τ Y).natDegree ≤ d.n) ∧
    (success p τ ↔ Bridge.Missing (d.L-d.a : ℕ) (V d τ)) ∧
    evaluate F₀ τ = (asPolynomial (scaledMinor d τ (pivot d))).coeff 0

def HeightCertificate : Prop :=
  ∀ d : Size, d.allowed →
    Fintype.card (Vars d) = d.m*d.N ∧
    (∃ p F₀, costData d p F₀) ∧
    ∀ p F₀, costData d p F₀ →
      ∃ τ : Params, nested (expBound d) τ ∧ success p τ

def FixedPivot : Prop :=
  ∀ d : Size, d.allowed →
    let τ := τstar d
    (∀ i, pivotIndex d i < d.N) ∧ StrictMono (pivot d) ∧
    ∃ f : RPoly, scaledMinor d τ (pivot d) = embed f ∧ f.coeff 0 ≠ 0

def DyadicChoice : Prop :=
  ∀ d : Size, d.allowed →
    let τ := τstar d
    let q := -(T τ)
    nested (expBound d) τ ∧ validQ q ∧ 0 < τ 2 ∧
    (d.moving → c d τ = δ q / τ 0) ∧
    validQ (multiplier d q) ∧ 0 < clear d τ ∧
    succeeds d (multiplier d q) (c d τ) (τ 2) ∧
    rationalRows (V d τ) ∧ Bridge.Missing (d.L-d.a : ℕ) (V d τ)

/-- The common denominator for the later integer systems is independent
of the selected minor, its coefficient, and the requested margin. -/
def DyadicHeight : Prop :=
  ∀ d : Size, d.allowed →
    let r₃ := (8*expBound d)^3
    let a := bits d*r₃
    let C₀ := bits d*(r₃+1)
    ∀ I, ∃ f : RPoly, scaledMinor d (τstar d) I = embed f ∧ f.natDegree ≤ d.n ∧
      ∀ j, ∃ z : ℤ, (2:ℝ)^a * f.coeff j = z ∧ z.natAbs ≤ 2^C₀

end Dilation.Dyadic
end CriticalFeedback
