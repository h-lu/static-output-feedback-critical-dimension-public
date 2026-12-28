module

public import Support.Model
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree

/-! Section 2. State-space realization, the disk estimate and both transfers. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback

abbrev PlantOver (F : Type) (m p : ℕ) :=
  Mat F (m*p) (m*p) × Mat F (m*p) p × Mat F m (m*p)

def entriesLE {F : Type} [CommRing F] {r c : ℕ} (d : ℕ)
    (V : Mat (Polynomial F) r c) : Prop :=
  ∀ i j, (V i j).natDegree ≤ d

def coefficient {F : Type} [CommRing F] {r c : ℕ} (V : Mat (Polynomial F) r c)
    (d : ℕ) : Mat F r c := V.map (fun f => f.coeff d)

def atPoint {F : Type} [CommRing F] {r c : ℕ} (V : Mat (Polynomial F) r c)
    (z : F) : Mat F r c := V.map (Polynomial.eval z)

def complementaryDet {m p : ℕ} (Y : BasisMat ℝ m p) (K : Mat RPoly (m+p) p) : RPoly :=
  (beside (Y.map C) K).det

/-- Definition 2.1. In particular c = 0 is tested. -/
def Excludes {m p : ℕ} (V : Mat RPoly m (m+p)) : Prop :=
  entriesLE p V ∧ ∀ Y : BasisMat ℝ m p, Frame Y → OffLine (planeDet V Y) (X ^ (m*p))

/-- (2.2) including det H = 0. -/
def extended {F : Type} [Field F] {m p : ℕ} (S : PlantOver F m p)
    (Y : BasisMat F m p) : Polynomial F :=
  (Matrix.fromBlocks S.1.charmatrix ((-(S.2.1 * lower Y)).map C)
    ((-S.2.2).map C) ((upper Y).map C)).det

def ExtendedIdentities : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∀ (F : Type) [Field F] (S : PlantOver F m p) (Y : BasisMat F m p),
      (extended S Y).natDegree ≤ m*p ∧
      (extended S Y).coeff (m*p) = (upper Y).det ∧
      (∀ D : Mat F m m, extended S (Y * D) = C D.det * extended S Y) ∧
      ((upper Y).det ≠ 0 → extended S Y =
        C (upper Y).det *
          (S.1 + S.2.1 * (lower Y * (upper Y)⁻¹) * S.2.2).charpoly)) ∧
    (∀ (S : Plant m p) (K : Gain m p),
      extended S (graph K) = (closedLoop S K).charpoly) ∧
    ∀ i : ℕ, Continuous (fun x : Plant m p × BasisMat ℝ m p =>
      (extended x.1 x.2).coeff i)

/-- State indices are flattened as (block,within block). -/
def blockPos (m p : ℕ) (i : Fin (m*p)) : Fin p × Fin m :=
  finProdFinEquiv.symm (finCongr (Nat.mul_comm m p) i)

/-- Lemma 2.2. W = [D −P]. The right block must be negated in B. -/
def realization {m p : ℕ} (W : Mat RPoly m (m+p)) : Plant m p :=
  let b := blockPos m p
  (Matrix.of fun i j =>
      if (b j).1.val = 0 then
        - (W (b i).2 (Fin.castAdd p (b j).2)).coeff (p - 1 - (b i).1.val)
      else if (b i).1.val + 1 = (b j).1.val ∧ (b i).2 = (b j).2 then 1 else 0,
    Matrix.of fun i j => - (W (b i).2 (Fin.natAdd m j)).coeff (p - 1 - (b i).1.val),
    Matrix.of fun i j => if (b j).1.val = 0 ∧ i = (b j).2 then 1 else 0)

def Normalized {m p : ℕ} (W : Mat RPoly m (m+p)) : Prop :=
  entriesLE p W ∧ coefficient W p = beside (1 : Mat ℝ m m) (0 : Mat ℝ m p)

def Realize : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ W : Mat RPoly m (m+p), Normalized W →
    ∀ Y : BasisMat ℝ m p, Frame Y → extended (realization W) Y = planeDet W Y

def Unimodular {m : ℕ} (U : Mat RPoly m m) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ U.det = C c

/-- Lemma 2.3. Full rank of the leading rows forces every row degree to be p. -/
def RowReduction : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ V : Mat RPoly m (m+p), BaseFree V → minorsLE (m*p) V →
    ∃ U : Mat RPoly m m, Unimodular U ∧
      entriesLE p (U * V) ∧ (coefficient (U * V) p).rank = m ∧
      (∃ I, (minor V I).natDegree = m*p) ∧
      ∀ z : ℝ, (atPoint (U * V) z).rank = m ∧ (atPoint V z).rank = m

def reversed {m p : ℕ} (V : Mat RPoly m (m+p)) (D : Mat ℝ (m+p) (m+p)) :
    Mat RPoly m (m+p) := (V.map (reflect p)) * D.map C

def ReverseRealize : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ V : Mat RPoly m (m+p), Excludes V →
    ∃ D : Mat ℝ (m+p) (m+p), D.det ≠ 0 ∧
      atPoint V 0 * D = beside (1 : Mat ℝ m m) (0 : Mat ℝ m p) ∧
      Normalized (reversed V D) ∧
      ∀ Y : BasisMat ℝ m p, Frame Y →
        extended (realization (reversed V D)) Y = reflect (m*p) (planeDet V (D * Y)) ∧
        0 < (extended (realization (reversed V D)) Y).natDegree

def positiveNorm (d : ℕ) (f : RPoly) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range d, (f.coeff (i+1)) ^ 2)

def HasDiskRoot (R : ℝ) (f : RPoly) : Prop :=
  ∃ z : ℂ, ‖z‖ ≤ R ∧ f.eval₂ Complex.ofRealHom z = 0

def DiskEstimate : Prop :=
  ∀ (n : ℕ) (L R : ℝ) (f : RPoly), 0 < R → f.natDegree ≤ n →
    |f.coeff 0| ≤ L → ¬ HasDiskRoot R f →
    positiveNorm n f ≤ L * ((1 + 1/R)^n - 1)

/-- The same c, L, R work over a whole neighborhood and every normalized frame. -/
def UniformDisk : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ S₀ : Plant m p,
    (∀ Y : BasisMat ℝ m p, Frame Y → 0 < (extended S₀ Y).natDegree) →
    ∃ (U : Set (Plant m p)) (c L R : ℝ), S₀ ∈ U ∧ IsOpen U ∧
      0 < c ∧ 0 ≤ L ∧ 0 < R ∧ L * ((1 + 1/R)^(m*p) - 1) < c ∧
      ∀ S ∈ U,
        (∀ Y ∈ stiefel m (m+p), c ≤ positiveNorm (m*p) (extended S Y) ∧
          |(extended S Y).coeff 0| ≤ L ∧ HasDiskRoot R (extended S Y)) ∧
        ∀ K : Gain m p, ∃ z ∈ complexSpectrum (closedLoop S K), ‖z‖ ≤ R

def translate {m p : ℕ} (h : ℝ) (S : Plant m p) : Plant m p :=
  (S.1 + h • 1, S.2.1, S.2.2)

def ShiftMargin : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (U : Set (Plant m p)) (R : ℝ),
    U.Nonempty → IsOpen U → 0 < R →
    (∀ S ∈ U, ∀ K : Gain m p, ∃ z ∈ complexSpectrum (closedLoop S K), ‖z‖ ≤ R) →
    ∀ M : ℝ, 0 < M →
      let V := translate (R+M+1) '' U
      V.Nonempty ∧ IsOpen V ∧
        ∀ S ∈ V, ∀ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop S K) > M

/-- Proposition 2.4. -/
def Transfer : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (V : Mat RPoly m (m+p)),
    Excludes V → Margin m p hm hp

abbrev RF := RatFunc ℝ

def embed : RPoly →+* RF := algebraMap RPoly RF

def ratDet {m N : ℕ} (R : Mat RF m N) (Y : Mat ℝ N m) : RF :=
  (R * Y.map (algebraMap ℝ RF)).det

def rationalMinors {m N : ℕ} (n : ℕ) (R : Mat RF m N) : Prop :=
  ∀ I, ∃ f : RPoly, f.natDegree ≤ n ∧ minor R I = embed f

def nonconstantDet {m N : ℕ} (R : Mat RF m N) : Prop :=
  ∀ Y : Mat ℝ N m, Frame Y → ∀ c : ℝ, ratDet R Y ≠ algebraMap ℝ RF c

def rationalTest {m p : ℕ} (R : Mat RF m (m+p)) : Prop :=
  rationalMinors (m*p) R ∧ nonconstantDet R

def inSaturation {m N : ℕ} (R : Mat RF m N) (v : Fin N → RPoly) : Prop :=
  ∃ a : Fin m → RF, Matrix.vecMul a R = embed ∘ v

/-- The row lattice is saturated. Its basis extends to an invertible polynomial
matrix. The common factor for its maximal minors is a nonzero real scalar. -/
def Saturation : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ R : Mat RF m (m+p), rationalTest R →
    ∃ (V : Mat RPoly m (m+p)) (T : Mat RPoly p (m+p)) (c : ℝ),
      Unimodular (stack V T) ∧
      (∀ v, inSaturation R v ↔ ∃ a : Fin m → RPoly, Matrix.vecMul a V = v) ∧
      (∃ u : (Fin m → Fin (m+p)) → RPoly, (∑ I, u I * minor V I) = 1) ∧
      c ≠ 0 ∧ (∀ I, minor R I = algebraMap ℝ RF c * embed (minor V I)) ∧
      minorsLE (m*p) V ∧ (∀ Y : BasisMat ℝ m p, Frame Y → 0 < (planeDet V Y).natDegree)

def ComplementTest {m p : ℕ} (K : Mat RPoly (m+p) p) (σ : ℝ) : Prop :=
  entriesLE m K ∧ ∀ Y : BasisMat ℝ m p, Frame Y →
    OffLine (complementaryDet Y K) ((X - C σ) ^ (m*p))

def ComplementBridge : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∀ Y : Mat ℝ (m+p) p, Frame Y →
      ∃ (Z : BasisMat ℝ m p) (c : ℝ), Frame Z ∧
        spanCols Z = LinearMap.ker Yᵀ.toLin' ∧ c ≠ 0 ∧
        ∀ K : Mat RPoly (m+p) p,
          complementaryDet Z K = C c * (Yᵀ.map C * K).det) ∧
    ∀ (K : Mat RPoly (m+p) p) (σ : ℝ), ComplementTest K σ →
      Excludes (m := p) (p := m)
        ((K.map (fun f => f.comp (X + C σ)))ᵀ.submatrix id (finCongr (Nat.add_comm p m)))

/-- Corollary 2.6, including identically zero individual minors. -/
def RationalTransfer : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
    (∀ R : Mat RF m (m+p), rationalTest R → BothOrders m p hm hp) ∧
    (∀ (K : Mat RPoly (m+p) p) (σ : ℝ), ComplementTest K σ → BothOrders m p hm hp)

end CriticalFeedback
