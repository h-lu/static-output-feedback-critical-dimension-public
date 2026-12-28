module

public import Support.Grassmann
public import Support.Positive

/-!
# Polynomial and plant bridges in V2, §§1–2

Here the input matrix can have poles. The exponent is one fixed integer for
all frames. Every result below is an obligation, including existence of the
normalizations, the generic locus, and the witness without complex base points.
-/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Bridge

def t : RF := embed X

def subst (u r : RF) : RF :=
  r.num.eval₂ (algebraMap ℝ RF) u / r.denom.eval₂ (algebraMap ℝ RF) u

def scaled {m N : ℕ} (k : ℤ) (V : Mat RF m N) (Y : Mat ℝ N m) : RF :=
  t ^ k * ratDet V Y

def misses (n : ℕ) (r : RF) : Prop :=
  ∃ f : RPoly, f.natDegree ≤ n ∧ r = embed f ∧ OffLine f (X ^ n)

/-- Equation (2.5). The quantifier covers the whole real Grassmannian. -/
def Missing {m p : ℕ} (k : ℤ) (V : Mat RF m (m+p)) : Prop :=
  ∀ Y : BasisMat ℝ m p, Frame Y → misses (m*p) (scaled k V Y)

def ScaledMinors : Prop :=
  ∀ (m p : ℕ) (k : ℤ) (V : Mat RF m (m+p)), 0 < m → 0 < p →
    Missing k V →
      (∀ I, ∃ f : RPoly, f.natDegree ≤ m*p ∧ t^k * minor V I = embed f) ∧
      ∃ (W : Mat RPoly m (m+p)) (T : Mat RPoly p (m+p)) (a : ℝ),
        Unimodular (stack W T) ∧ a ≠ 0 ∧
        (∀ v, inSaturation V v ↔ ∃ u : Fin m → RPoly, vecMul u W = v) ∧
        (∀ I, t^k * minor V I = algebraMap ℝ RF a * embed (minor W I)) ∧
        (∀ Y : BasisMat ℝ m p, scaled k V Y =
          algebraMap ℝ RF a * embed (planeDet W Y)) ∧
        Admissible W ∧ Excludes W ∧ (coefficient W p).rank = m ∧ (atPoint W 0).rank = m

/-- The two earlier tests have different orientations. -/
def ChangesOfVariable : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∀ V : Mat RPoly m (m+p), Excludes V → Missing 0 (V.map embed)) ∧
    ∀ R : Mat RF m (m+p), rationalTest R →
      let V := R.map (subst t⁻¹)
      Missing (m*p : ℕ) V ∧
      ∀ Y : BasisMat ℝ m p, Frame Y →
        ∃ f : RPoly, f.natDegree ≤ m*p ∧ ratDet R Y = embed f ∧
          scaled (m*p : ℕ) V Y = embed (reflect (m*p) f)

/-- Reversal of the scaled determinant multiplies exactly one row by t^(mp-k). -/
def reciprocalRows {m p : ℕ} (k : ℤ) (V : Mat RF m (m+p)) : Mat RF m (m+p) :=
  Matrix.of fun i j =>
    (if i.val = 0 then t^((m*p : ℕ) - k : ℤ) else 1) * subst t⁻¹ (V i j)

/-- A direct interface to the previously checked nonconstant-determinant test.
The reversed polynomial may have degree strictly less than mp. -/
def ReverseTest : Prop :=
  ∀ (m p : ℕ) (k : ℤ) (V : Mat RF m (m+p)), 0 < m → 0 < p →
    Missing k V →
      let R := reciprocalRows k V
      rationalTest R ∧
      ∀ Y : BasisMat ℝ m p, Frame Y →
        ∃ f : RPoly, f.natDegree ≤ m*p ∧ scaled k V Y = embed f ∧
          ratDet R Y = embed (reflect (m*p) f) ∧ 0 < (reflect (m*p) f).natDegree

def Proposition21 : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (V : Mat RF m (m+p)) (k : ℤ),
    Missing k V → Margin m p hm hp

/-- Independence of the test from the representing basis over either field. -/
def PlaneScaling : Prop :=
  ∀ (F : Type) [Field F] (m p : ℕ) (V : Mat (Polynomial F) m (m+p)),
    (∀ (Y : BasisMat F m p) (D : Mat F m m),
      planeDet V (Y * D) = C D.det * planeDet V Y) ∧
    (∀ W : Planes F m (m+p), ∃ Y : BasisMat F m p, Frame Y ∧ spanCols Y = W.val) ∧
    ∀ Y Z : BasisMat F m p, Frame Y → Frame Z → spanCols Y = spanCols Z →
      ∃ c : F, c ≠ 0 ∧ planeDet V Z = C c * planeDet V Y

/-- A Cauchy–Binet coefficient map. There is no bound on individual entries. -/
def MinorForms : Prop :=
  ∀ (F : Type) [Field F] (m p : ℕ) (V : Mat (Polynomial F) m (m+p)),
    minorsLE (m*p) V → ∀ Y : BasisMat F m p,
      planeDet V Y = ∑ I : Degree.Pivot m (m+p),
        (minor V I.val) * C (Degree.plucker Y I) ∧ (planeDet V Y).natDegree ≤ m*p

/-- Select any nonzero coefficient, not necessarily the top coefficient.
The n equations impose proportionality before excluding the zero scalar. -/
def LineForms : Prop :=
  ∀ (m p : ℕ) (V : Mat RPoly m (m+p)) (T : RPoly),
    Admissible V → T ≠ 0 → T.natDegree ≤ m*p →
    ∀ j : Fin (m*p+1), T.coeff j.val ≠ 0 →
      ∃ H : Degree.Forms ℝ m (m+p) (m*p), ∀ Y : BasisMat ℝ m p,
        (∀ i, let k := (j.succAbove i).val
              Degree.equations H Y i =
                T.coeff j.val * (planeDet V Y).coeff k - T.coeff k * (planeDet V Y).coeff j.val) ∧
        (Degree.equations H Y = 0 ↔ ∃ c : ℝ, planeDet V Y = C c * T)

def OddPolynomial : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p → Odd (Degree.count m p) →
    ∀ V : Mat RPoly m (m+p), Admissible V → BaseFree V →
      ∀ T : RPoly, T ≠ 0 → T.natDegree ≤ m*p →
        ∃ (Y : BasisMat ℝ m p) (c : ℝ), Frame Y ∧ c ≠ 0 ∧ planeDet V Y = C c * T

def ComplexSections : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∀ H : Degree.Forms ℂ m (m+p) (m*p), (Degree.sections H).Nonempty) ∧
    ∀ V : Mat RPoly m (m+p), minorsLE (m*p) V → BaseFree (Degree.complexRows V) →
      Admissible V ∧
      ∀ f : RPoly, f.natDegree ≤ m*p →
        ∃ u : (Fin m → Fin (m+p)) → ℝ, (∑ I, C (u I) * minor V I) = f

/-- The prescribed leading block in (2.6). The inner variable is z. -/
def oscillator (m p : ℕ) : Mat RPoly m (m+p) :=
  Matrix.of fun i j => ((X : Polynomial RPoly)^i.val * (C X - X)^p).coeff j.val

def OscillatorWitness : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    Normalized (oscillator m p) ∧ BaseFree (Degree.complexRows (oscillator m p))

def observability {m p : ℕ} (S : Plant m p) : Mat ℝ (m*p) (m*p) :=
  Matrix.of fun i j => (S.2.2 * S.1 ^ (blockPos m p i).1.val) (blockPos m p i).2 j

def companionOf {m p : ℕ} (S : Plant m p) (W : Mat RPoly m (m+p)) : Prop :=
  Normalized W ∧
  ∃ T : Mat ℝ (m*p) (m*p), T.det ≠ 0 ∧
    realization W = (T * S.1 * T⁻¹, T * S.2.1, S.2.2 * T⁻¹) ∧
    ∀ Y : BasisMat ℝ m p, Frame Y → extended S Y = planeDet W Y

def CompanionCoordinates : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    let U := {S : Plant m p | (observability S).det ≠ 0}
    IsOpen U ∧ Dense U ∧
    ∀ S ∈ U, ∃ W, companionOf S W

/-- Lemma 2.2, with an explicit intersection of dense open sets. -/
def GenericPlants : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    let G := {S ∈ Degree.good m p | (observability S).det ≠ 0}
    IsOpen G ∧ Dense G ∧
    ∀ S ∈ G, ∃ W, companionOf S W ∧ Admissible W ∧ BaseFree (Degree.complexRows W)

def Witness {m p : ℕ} (V : Mat RPoly m (m+p)) : Prop :=
  Admissible V ∧ BaseFree (Degree.complexRows V) ∧
  ∀ Y : BasisMat ℝ m p, Frame Y → OffLine (planeDet V Y) (X^(m*p))

def NegativePolynomial : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (U : Set (Plant m p)),
    U.Nonempty → IsOpen U → Disjoint U (stabilizable m p hm hp) →
    ∃ (S : Plant m p) (W : Mat RPoly m (m+p)),
      S ∈ U ∧ companionOf S W ∧ BaseFree (Degree.complexRows W) ∧
      Admissible W ∧ Witness (W.map (fun f => f.comp (X - 1)))

def OpenLoopExamples : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
    ((-1, 0, 0) : Plant m p) ∈ stableOpenLoop m p hm hp ∧
    IsOpen (stableOpenLoop m p hm hp) ∧
    stableOpenLoop m p hm hp ⊆ stabilizable m p hm hp

end CriticalFeedback.Bridge
