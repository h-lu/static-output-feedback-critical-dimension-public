module

public import Support.Effective
public import Support.Two
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Appendix B, the inside-out choice of two-channel operators. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology

namespace CriticalFeedback.Effective

def sumSq (d : ℕ) (f : RPoly) : ℝ :=
  ∑ i ∈ Finset.range d, (f.coeff i)^2

def normOne (f : RPoly) : ℝ := ∑ i ∈ Finset.range (f.natDegree+1), |f.coeff i|

def twoQ (d ℓ : ℕ) := (ℓ+2)*(d+1)

def twoHeight (d ℓ A : ℕ) (T : RPoly) : ℕ :=
  2^(2*A) * (4*(twoQ d ℓ+1)^2 + (4*⌈normOne T⌉₊*ℓ*(d+1)^5)^2)

def twoExponent (d ℓ A : ℕ) (T : RPoly) :=
  exponent (twoQ d ℓ) 8 10 (Nat.clog 2 (twoHeight d ℓ A T))

def integerPoly (f : RPoly) : Prop := ∀ i, ∃ n : ℤ, f.coeff i = n

def clearsOperator (d A : ℕ) (M : RPoly → RPoly) : Prop :=
  ∀ j ≤ d, integerPoly (C ((2 : ℝ)^A) * M (X^j))

abbrev TupleCoord (d ℓ k : ℕ) :=
  Fin (k+1) ⊕ Fin (k+1) ⊕ (Fin ℓ × Fin (d-k+1))

def polyOf {n : ℕ} (x : Fin n → ℝ) : RPoly := ∑ i, monomial i.val (x i)

def twoCost (d ℓ k A : ℕ) (T : RPoly) (M : RPoly → RPoly)
    (ε : ℝ) (y : TupleCoord d ℓ k → ℝ) : ℝ :=
  let f := polyOf (fun i : Fin (k+1) => y (.inl i))
  let g := polyOf (fun i : Fin (k+1) => y (.inr (.inl i)))
  let h := fun j : Fin ℓ => polyOf (fun i : Fin (d-k+1) => y (.inr (.inr (j,i))))
  let D := Two.alternating (Two.perturb ε M) h f g
  2^(2*A) * (sumSq (2*d+1) (C (T.coeff 0) * D - C (D.coeff 0) * T) +
    (coeffDot k f f - 1)^2 + (coeffDot k g g - 1)^2 + (coeffDot k f g)^2 +
    ((∑ j, coeffDot (d-k) (h j) (h j)) - 1)^2)

def TwoCostBound : Prop :=
  ∀ (d ℓ k A : ℕ) (T : RPoly) (M : RPoly → RPoly),
    Two.Admissible d → Two.Target d T → integerPoly T → 1 ≤ ℓ → 1 ≤ k → k ≤ d →
    Two.step d ℓ T M → clearsOperator (d/2) A M →
    (∀ j ≤ d/2, normOne (M (X^j)) ≤ (d/2 : ℕ)+1) →
    Fintype.card (TupleCoord d ℓ k) ≤ twoQ d ℓ ∧
    ∃ P : ZPoly (Fin 1 ⊕ TupleCoord d ℓ k),
      (∀ τ y, cost P τ y = twoCost d ℓ k A T M (τ 0) y) ∧
      height P ≤ twoHeight d ℓ A T ∧
      Fits P 8 10 (Nat.clog 2 (twoHeight d ℓ A T)) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), success P (fun _ => ε))

/-- At depth i the target has undergone i odd-part operations.
A is the incoming denominator exponent for M, not for the new operator. -/
structure Stage where
  op : RPoly → RPoly
  A : ℕ
  E : ℕ

def depth (d : ℕ) := padicValNat 2 d
def stageD (d i : ℕ) := d / 2^i
def stageT (d i : ℕ) : RPoly := oddPart^[i] ((1+X)^(2*d-2))

def Chain (d ℓ : ℕ) (s : ℕ → Stage) : Prop :=
  ∀ i ≤ depth d,
    let m := stageD d i
    let M := if i = depth d then (fun f : RPoly => derivative f) else (s (i+1)).op
    let u := if i = depth d then 0 else (s (i+1)).A + (s (i+1)).E
    (s i).A = u ∧ (s i).E = twoExponent m (2^i*ℓ) u (stageT d i) ∧
      (s i).op = Two.perturb (dyadic (s i).E) M

def TwoChoice : Prop :=
  ∀ (d ℓ : ℕ), Two.Admissible d → 1 ≤ ℓ →
    (∃ s, Chain d ℓ s) ∧
    ∀ s, Chain d ℓ s →
      (∀ i ≤ depth d,
        let m := stageD d i
        Two.Works m (2^i*ℓ) (stageT d i) (s i).op ∧
        clearsOperator m ((s i).A + (s i).E) (s i).op ∧
        ∀ j ≤ m, normOne ((s i).op (X^j)) ≤ m+1) ∧
      (ℓ = 1 → Excludes (Two.rows (d-1) (s 0).op))

end CriticalFeedback.Effective
