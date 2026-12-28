module

public import Statement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Algebra.Polynomial.Reverse

/-!
## Coordinate conventions and the compact real Grassmannian

All named obligations in Support are definitions of propositions.
They supply no facts to any declaration in the challenge.
-/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback

def stack {F : Type} {r s c : ℕ} (A : Mat F r c) (B : Mat F s c) : Mat F (r+s) c :=
  (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id

def beside {F : Type} {r c d : ℕ} (A : Mat F r c) (B : Mat F r d) : Mat F r (c+d) :=
  (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm

def upper {F : Type} {m p : ℕ} (Y : BasisMat F m p) : Mat F m m :=
  Y.submatrix (Fin.castAdd p) id

def lower {F : Type} {m p : ℕ} (Y : BasisMat F m p) : Mat F p m :=
  Y.submatrix (Fin.natAdd m) id

def graph {m p : ℕ} (K : Gain m p) : BasisMat ℝ m p := stack 1 K

def spanCols {F : Type} [Field F] {N m : ℕ} (Y : Mat F N m) :
    Submodule F (Fin N → F) := LinearMap.range Y.toLin'

abbrev Planes (F : Type) [Field F] (m N : ℕ) :=
  {P : Submodule F (Fin N → F) // Module.finrank F P = m}

/-- Embedded model of the compact real Grassmannian, with its subspace topology. -/
def projectors (m N : ℕ) : Set (Mat ℝ N N) :=
  {Q | Qᵀ = Q ∧ Q * Q = Q ∧ Q.rank = m}

def stiefel (m N : ℕ) : Set (Mat ℝ N m) := {Y | Yᵀ * Y = 1}

def graphPlanes (m p : ℕ) : Set (Mat ℝ (m+p) (m+p)) :=
  {Q | Q ∈ projectors m (m+p) ∧ ∃ K : Gain m p, spanCols Q = spanCols (graph K)}

def sizeSq {r c : ℕ} (A : Mat ℝ r c) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

/-- Correspondence with *every* m-dimensional real subspace and all its bases. -/
def GrassmannModel : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    IsCompact (projectors m (m+p)) ∧ IsCompact (stiefel m (m+p)) ∧
    (∀ W : Planes ℝ m (m+p),
      (∃! Q, Q ∈ projectors m (m+p) ∧ spanCols Q = W.val) ∧
      ∃ Y ∈ stiefel m (m+p), spanCols Y = W.val) ∧
    (∀ Y ∈ stiefel m (m+p), Frame Y ∧ Y * Yᵀ ∈ projectors m (m+p) ∧
      spanCols (Y * Yᵀ) = spanCols Y) ∧
    (∀ Y : BasisMat ℝ m p, Frame Y →
      ∃ D : Mat ℝ m m, D.det ≠ 0 ∧ Y * D ∈ stiefel m (m+p)) ∧
    (∀ Y Z : BasisMat ℝ m p, Frame Y → Frame Z →
      (spanCols Y = spanCols Z ↔ ∃ D : Mat ℝ m m, D.det ≠ 0 ∧ Z = Y * D))

/-- The big cell and its actual closure, including all nongraph planes. -/
def GraphClosure : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    closure (graphPlanes m p) = projectors m (m+p) ∧
    (∀ K : Gain m p, Frame (graph K) ∧ upper (graph K) = 1 ∧ lower (graph K) = K) ∧
    ∀ Y : BasisMat ℝ m p, Frame Y →
      ((upper Y).det ≠ 0 ↔ ∃ K : Gain m p, spanCols Y = spanCols (graph K)) ∧
      ((upper Y).det ≠ 0 → Y = graph (lower Y * (upper Y)⁻¹) * upper Y)

/-- Any sequence of normalized gain graphs admits a convergent subsequence.
If sizes tend to infinity, each such limit has singular upper block. -/
def GraphLimits : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
  ∀ (K : ℕ → Gain m p) (Y : ℕ → BasisMat ℝ m p),
    (∀ i, Y i ∈ stiefel m (m+p) ∧ spanCols (Y i) = spanCols (graph (K i))) →
    (∃ (φ : ℕ → ℕ) (Z : BasisMat ℝ m p),
      StrictMono φ ∧ Z ∈ stiefel m (m+p) ∧ Tendsto (Y ∘ φ) atTop (𝓝 Z)) ∧
    (Tendsto (fun i => sizeSq (K i)) atTop atTop →
      ∀ (φ : ℕ → ℕ) (Z : BasisMat ℝ m p), StrictMono φ →
        Tendsto (Y ∘ φ) atTop (𝓝 Z) → (upper Z).det = 0)

/-- Entrywise topology and the sign, degree, root, eigenvector and maximum tests. -/
def SpectralModel : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (L : Mat ℝ n n),
    L.charpoly = ((X : RPoly) • (1 : Mat RPoly n n) - L.map C).det ∧
    L.charpoly.Monic ∧ L.charpoly.natDegree = n ∧
    (complexSpectrum L).Finite ∧ (complexSpectrum L).Nonempty ∧
    IsGreatest (Complex.re '' complexSpectrum L) (abscissa hn L) ∧
    (∀ z : ℂ, (z ∈ complexSpectrum L ↔ L.charpoly.eval₂ Complex.ofRealHom z = 0) ∧
      (z ∈ complexSpectrum L ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧
        (L.map Complex.ofReal).mulVec v = z • v)) ∧
    (∀ M : ℝ, abscissa hn L > M ↔ ∃ z ∈ complexSpectrum L, M < z.re)

def PlantTopology : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
    (∀ (S : ℕ → Plant m p) (T : Plant m p), Tendsto S atTop (𝓝 T) ↔
      (∀ i j, Tendsto (fun k => (S k).1 i j) atTop (𝓝 (T.1 i j))) ∧
      (∀ i j, Tendsto (fun k => (S k).2.1 i j) atTop (𝓝 (T.2.1 i j))) ∧
      (∀ i j, Tendsto (fun k => (S k).2.2 i j) atTop (𝓝 (T.2.2 i j)))) ∧
    Continuous (fun x : Plant m p × Gain m p =>
      abscissa (Nat.mul_pos hm hp) (closedLoop x.1 x.2)) ∧
    (∀ K : Gain m p, IsOpen {S : Plant m p |
      abscissa (Nat.mul_pos hm hp) (closedLoop S K) < 0}) ∧
    IsOpen (stabilizable m p hm hp)

def swapPlant {m p : ℕ} (S : Plant m p) : Plant p m :=
  let e := finCongr (Nat.mul_comm m p)
  (S.1ᵀ.submatrix e.symm e.symm, S.2.2ᵀ.submatrix e.symm id,
    S.2.1ᵀ.submatrix id e.symm)

def TransposeModel : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
    (∃ e : Plant m p ≃ₜ Plant p m, (∀ S, e S = swapPlant S) ∧
      ∀ T, e.symm T = swapPlant T) ∧
    (∀ S : Plant m p, S ∈ stabilizable m p hm hp ↔
      swapPlant S ∈ stabilizable p m hp hm) ∧
    ∀ (S : Plant m p) (K : Gain m p),
      let e := finCongr (Nat.mul_comm m p)
      let L := closedLoop S K
      let R := closedLoop (swapPlant S) Kᵀ
      R = Lᵀ.submatrix e.symm e.symm ∧ R.charpoly = L.charpoly ∧
      complexSpectrum R = complexSpectrum L ∧
      abscissa (Nat.mul_pos hp hm) R = abscissa (Nat.mul_pos hm hp) L

def Assignment (m p : ℕ) : Prop :=
  ∃ V : Set (Plant m p), IsOpen V ∧ Dense V ∧
    ∀ S ∈ V, ∀ T : RPoly, T.Monic → T.natDegree = m*p →
      ∃ K : Gain m p, (closedLoop S K).charpoly = T

def Margin (m p : ℕ) (hm : 0 < m) (hp : 0 < p) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ U : Set (Plant m p), U.Nonempty ∧ IsOpen U ∧
    ∀ S ∈ U, ∀ K : Gain m p, abscissa (Nat.mul_pos hm hp) (closedLoop S K) > M

def BothOrders (m p : ℕ) (hm : 0 < m) (hp : 0 < p) : Prop :=
  Margin m p hm hp ∧ Margin p m hp hm

def DensityConsequences : Prop :=
  ∀ (m p : ℕ) (hm : 0 < m) (hp : 0 < p),
    (Assignment m p → (Dense (stabilizable m p hm hp) ∧
      ∃ V : Set (Plant m p), IsOpen V ∧ Dense V ∧ V ⊆ stabilizable m p hm hp ∧
        ∀ S ∈ V, ∃ K : Gain m p, (closedLoop S K).charpoly = (X + 1) ^ (m*p))) ∧
    (Margin m p hm hp → ¬ Dense (stabilizable m p hm hp))

end CriticalFeedback
