module

public import Support.Conclusion
public import Support.Mix

/-!
# V2 case assembly and the affected roots, §19.4

This reading root also brings in the historical interfaces for type comparison.
The V2 branch predicates and conclusions below have no V1 coverage guard.
-/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Classification

def positive (m p : ℕ) : Prop :=
  min m p = 1 ∨ (min m p = 2 ∧ ∃ j : ℕ, 2 ≤ j ∧ max m p = 2^j-1)

def power (m p : ℕ) : Prop := ∃ k : ℕ, max m p + 1 = 2^k

/-- Bridge to the exact arithmetic predicate used by the checked positive proof. -/
def ArithmeticBridge : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (positive m p ↔ min m p = 1 ∨ (min m p = 2 ∧ power m p)) ∧
    (Odd (Degree.count m p) ↔ positive m p) ∧
    (Even (Degree.count m p) ↔ ¬ positive m p)

def dilation (m p : ℕ) : Prop :=
  ∃ d : Dilation.Size, d.allowed ∧ d.m = m ∧ d.p = p

def two (m p : ℕ) : Prop := m = 2 ∧ 2 ≤ p ∧ ¬ ∃ j : ℕ, p+1 = 2^j
def evenPair (m p : ℕ) : Prop := 4 ≤ m ∧ 4 ≤ p ∧ Even m ∧ Even p
def reflected (m p : ℕ) : Prop := m = 3 ∧ ∃ a : ℕ, 1 ≤ a ∧ p = 4*a-1
def route (m p : ℕ) : Prop := two m p ∨ evenPair m p ∨ dilation m p ∨ reflected m p

def DilationResidues : Prop :=
  ∀ m p : ℕ,
    dilation m p ↔ 3 ≤ m ∧ 3 ≤ p ∧ Odd p ∧
      (Even m ∨ (m%4 = 3 ∧ p%4 = 1) ∨ (Odd m ∧ 5 ≤ m ∧ m ≤ p ∧ m%4 = p%4))

def CompleteCases : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (Even (Degree.count m p) ↔ route m p ∨ route p m) ∧
    (route m p → 2 ≤ m ∧ 2 ≤ p) ∧
    (4 ≤ m → 4 ≤ p → Odd m ∨ Odd p → dilation m p ∨ dilation p m) ∧
    (min m p = 3 → dilation m p ∨ dilation p m ∨ reflected m p ∨ reflected p m)

def OrderedConstruction : Prop :=
  ∀ m p : ℕ, route m p →
    ∃ (k : ℤ) (V : Mat RF m (m+p)), Bridge.Missing k V

/-- Explicit matrices from the three retained constructions. The fourth
rational input is Dilation.Dyadic.DyadicChoice. -/
def RationalInputs : Prop :=
  (∀ p : ℕ, two 2 p →
    ∃ s, Effective.Chain (p+1) 1 s ∧
      let V := Two.rows p (s 0).op
      ratMatrix V ∧ Bridge.Missing 0 (V.map embed)) ∧
  (∀ (a b : ℕ) (ord : Effective.Ordering a b), 2 ≤ a → 2 ≤ b →
    let Z := Effective.complexInput a b ord
      (Effective.layers (Effective.evenExponent (2*a) (2*b)) (Effective.paramCount a b))
    let V := Geometry.realify Z
    ratMatrix V ∧ Bridge.Missing 0 (V.map embed)) ∧
  (∀ a : ℕ, 1 ≤ a →
    let τ := Effective.layers (Effective.reflectExponent a) (Reflection.J a+3)
    let V := (Effective.matrixAt a τ).map (Bridge.subst Bridge.t⁻¹)
    rationalRows V ∧ Bridge.Missing (Reflection.n a) V)

def RationalConstruction : Prop :=
  ∀ m p : ℕ, route m p →
    ∃ (k : ℤ) (V : Mat RF m (m+p)), rationalRows V ∧ Bridge.Missing k V

def EvenMargin : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p), Even (Degree.count m p) →
    Margin m p hm hp

def EvenWitness : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p → Even (Degree.count m p) →
    ∃ V : Mat RPoly m (m+p), Bridge.Witness V

/-- The radius and the pole bound use the dimensions in construction order.
Both numbers are unchanged when a plant is transposed. -/
def boxParameters (m p j : ℕ) (r R : ℝ) : Prop :=
  (route m p ∧ r = Box.radius m p j ∧ R = Box.R m p j) ∨
  (route p m ∧ r = Box.radius p m j ∧ R = Box.R p m j)

/-- Appendix A. Only the state translation depends on the requested margin. -/
def RationalBoxes : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p), Even (Degree.count m p) →
    (∃ V : Mat RPoly m (m+p), ratMatrix V ∧ Bridge.Witness V) ∧
    ∃ (S : Plant m p) (j : ℕ) (r R : ℝ), Box.ratPlant S ∧
      boxParameters m p j r R ∧ 0 < r ∧ 0 < R ∧
      (∀ S' ∈ Box.entryBox S r, ∀ K : Gain m p,
        ∃ z ∈ complexSpectrum (closedLoop S' K), ‖z‖ ≤ R) ∧
      ∀ M : ℝ, 0 < M →
        let T := translate (R + (⌈M⌉ : ℤ) + 1) S
        let U := Box.entryBox T r
        Box.ratPlant T ∧ T ∈ U ∧ IsOpen U ∧
        ∀ S' ∈ U, ∀ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop S' K) > M

end CriticalFeedback.Classification
