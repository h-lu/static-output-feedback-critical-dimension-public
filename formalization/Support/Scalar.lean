module

public import Support.Residues

/-! The limiting pair, pole equations and the scale of a hypothetical solution. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology Asymptotics

namespace CriticalFeedback.Reflection

structure Leading where
  b : ℕ
  ℓ : ℕ
  P : Row
  h : RPoly
  k : RPoly

def Leading.ok (e : Leading) (a : ℕ) : Prop :=
  2 ≤ e.b ∧ e.b + e.ℓ = d a ∧
  rowBound e.b e.P ∧ (∃ j, (e.P j).natDegree = e.b) ∧
  Primitive e.P ∧ Triple (e.P 0) (e.P 1) (e.P 2) ∧
  e.h.natDegree ≤ e.ℓ ∧ e.k.natDegree ≤ e.ℓ ∧ (e.h ≠ 0 ∨ e.k ≠ 0)

def represents (a : ℕ) (Y : Three a) (e : Leading) : Prop :=
  e.ok a ∧ (∀ j, F a Y j = e.h * e.P j) ∧ ∀ j, G a Y j = e.k * e.P j

def V (lam : ℝ) (P : Row) : Row :=
  fun j => cross P (moveRow lam P) j /ₘ X

def W (lam : ℝ) (P : Row) : RPoly :=
  dot (cross P (moveRow lam P)) (moveRow (lam^2) P) /ₘ (X^3)

def Dpoly (a : ℕ) (lam : ℝ) (h k : RPoly) : RPoly :=
  A a * dilate lam h + B a * dilate lam k

def Ypoly (a : ℕ) (lam : ℝ) (h k : RPoly) : RPoly :=
  Q a * dilate lam h - E a * dilate lam k

def PairLimit : Prop :=
  ∀ (a : ℕ) (lam : ℝ) (e : Leading), 1 ≤ a → lam < 0 → lam ≠ -1 → e.ok a →
    let P := e.P
    Dpoly a lam e.h e.k ≠ 0 ∧ Ypoly a lam e.h e.k ≠ 0 ∧
    V lam P ≠ 0 ∧ W lam P ≠ 0 ∧
    rowBound (2*e.b-2) (V lam P) ∧ (W lam P).natDegree ≤ 3*e.b-6 ∧
    (∀ j, X * V lam P j = cross P (moveRow lam P) j) ∧
    X^3 * W lam P = dot (cross P (moveRow lam P)) (moveRow (lam^2) P) ∧
    (∀ j, C lam * cross (V lam P) (moveRow lam (V lam P)) j =
      X * W lam P * moveRow lam P j)

def partials {J : ℕ} (z c : Fin J → ℝ) : RF :=
  ∑ i, scalar (c i) / (tRF - scalar (z i))

def twoLists {J : ℕ} (D : Nodes J) (lam : ℝ) (u v : Fin J → ℝ) : RF :=
  partials D.z u + partials (fun i => D.z i / lam) v

def rowValue (U : RRow) (x : ℝ) : Fin 3 → ℝ := fun j => value (U j) x

def resU {J : ℕ} (D : Nodes J) (lam : ℝ) (D₀ : RPoly) (P : Row)
    (i : Fin J) (j : Fin 3) : ℝ :=
  D.ξ i * D.z i * D₀.eval (D.z i) * D₀.eval (D.z i / lam) * (V lam P j).eval (D.z i)

/-- (7.9)–(7.10) via polynomial parts and prescribed simple fractions.
These equalities exclude any unlisted finite pole, including nonreal poles. -/
def ScalarData {J : ℕ} (a : ℕ) (D : Nodes J) (lam : ℝ) (e : Leading)
    (w Z : RF) (β : ℝ) : Prop :=
  let D₀ := Dpoly a lam e.h e.k
  let Y := Ypoly a lam e.h e.k
  let U := fun j => w * embed (V lam e.P j)
  U ≠ 0 ∧
  w * stretch lam w * embed (W lam e.P) / scalar lam = scalar β * embed Y - Z * embed D₀ ∧
  (∀ j, ∃ f : RPoly, f.natDegree ≤ 2*d a ∧
    U j = embed f + partials D.z (fun i => resU D lam D₀ e.P i j)) ∧
  Z = twoLists D lam
    (fun i => -D.ξ i * D₀.eval (D.z i / lam) *
      dot (rowValue U (lam * D.z i)) (evalRow e.P (D.z i)) / D.z i)
    (fun i => -D.ξ i * D₀.eval (D.z i) *
      dot (rowValue U (D.z i / lam)) (evalRow e.P (lam * D.z i)) / D.z i)

def ResidueWitness : Prop :=
  ∀ (a J : ℕ) (D : Nodes J) (lam : ℝ) (e : Leading),
    1 ≤ a → Valid a D → lam < 0 → lam ≠ -1 → e.ok a →
    ∃ i j, resU D lam (Dpoly a lam e.h e.k) e.P i j ≠ 0

def regular {J : ℕ} (a : ℕ) (D : Nodes J) (lam s : ℝ) (Y : Three a)
    (i : Fin J) : Mat ℝ 2 3 :=
  let H := ell a D lam s * Y
  Matrix.of fun k j =>
    (![F a Y, G a Y] k j).eval (D.z i) -
    ∑ l ∈ Finset.univ.erase i, s * D.ξ l * perp a (D.z l / lam) k * H l j / (D.z i-D.z l)

def correctionZ (a : ℕ) (lam : ℝ) (R : Mat RF 2 3) : RF :=
  embed (Q a) * response lam R 0 - embed (E a) * response lam R 1

def FiniteResidues : Prop :=
  ∀ (a J : ℕ) (D : Nodes J) (lam s c : ℝ) (Y : Three a),
    1 ≤ a → Valid a D → lam < 0 → (system a D lam s).det ≠ 0 →
    ratDet (matrix a D lam s) Y = scalar c →
      let R := rowsOn a D lam s Y
      let H := normal R
      let Z := correctionZ a lam R
      let l := ell a D lam s * Y
      let T := fun i j => ∑ k, omega a (D.z i / lam) k * regular a D lam s Y i k j
      response lam R 0 = scalar c * embed (E a) + embed (B a)*Z ∧
      response lam R 1 = scalar c * embed (Q a) - embed (A a)*Z ∧
      (∀ j, ∃ f : RPoly, f.natDegree ≤ 2*d a ∧
        H j = embed f + partials D.z (fun i => -s*D.ξ i * cross (l i) (T i) j)) ∧
      Z = twoLists D lam
        (fun i => -s*D.ξ i * dot (rowValue H (lam * D.z i)) (T i) / D.z i)
        (fun i => -s*D.ξ i * dot (rowValue H (D.z i / lam)) (l i) / D.z i) ∧
      (∀ j, cross H (stretch lam ∘ H) j / tRF =
        scalar c * (embed (Q a)*stretch lam (R 0 j) - embed (E a)*stretch lam (R 1 j)) -
        Z * (embed (A a)*stretch lam (R 0 j) + embed (B a)*stretch lam (R 1 j)))

/-- A bounded common denominator and a fixed numerator grade, through the
limit as well. This definition does not evaluate a quotient at its poles. -/
def RFConverges (D : RPoly) (grade : ℕ) (F : ℕ → RF) (G : RF) : Prop :=
  D ≠ 0 ∧ ∃ (u : ℕ → RPoly) (v : RPoly),
    (∀ i, embed D * F i = embed (u i)) ∧ embed D * G = embed v ∧ PolyLimit grade u v

def cleared (D : RPoly) (f : RF) : RPoly :=
  (embed D * f).num /ₘ (embed D * f).denom

def BadFrames {J : ℕ} (a : ℕ) (D : Nodes J) (lam : ℝ) (s c : ℕ → ℝ)
    (Y : ℕ → Three a) : Prop :=
  Tendsto s atTop (𝓝[>] 0) ∧ ∀ i, 0 < s i ∧ (system a D lam (s i)).det ≠ 0 ∧
    Y i ∈ stiefel 3 (N a) ∧ ratDet (matrix a D lam (s i)) (Y i) = scalar (c i)

/-- Lemma 7.4 for an arbitrary convergent sequence of frames. The constants
may vary, and they may vanish. -/
def ScalarLimit : Prop :=
  ∀ (a J : ℕ) (D : Nodes J) (lam : ℝ) (s c : ℕ → ℝ) (Y : ℕ → Three a) (Y₀ : Three a),
    1 ≤ a → Valid a D → admissible a lam → BadFrames a D lam s c Y →
    Tendsto Y atTop (𝓝 Y₀) →
    let R := fun i => rowsOn a D lam (s i) (Y i)
    let H := fun i => normal (R i)
    let Zs := fun i => correctionZ a lam (R i)
    let τ := fun i => rowNorm (cleared (nodeProduct D) ∘ H i)
    cross (F a Y₀) (G a Y₀) = 0 ∧
    Tendsto τ atTop (𝓝 0) ∧ IsBigO atTop s τ ∧ IsBigO atTop τ s ∧
    IsBigO atTop c (fun i => τ i ^ 2) ∧
    IsBigO atTop (fun i => coeffNorm (cleared (bothProduct D lam) (Zs i)))
      (fun i => s i * τ i) ∧
    ∃ (e : Leading) (φ : ℕ → ℕ) (w Z : RF) (β : ℝ),
      represents a Y₀ e ∧ StrictMono φ ∧ ScalarData a D lam e w Z β ∧
      Tendsto (fun i => c (φ i) / (s (φ i))^2) atTop (𝓝 β) ∧
      (∀ j, RFConverges (nodeProduct D) (J+2*d a)
        (fun i => H (φ i) j / scalar (s (φ i))) (w * embed (V lam e.P j))) ∧
      RFConverges (bothProduct D lam) (2*J)
        (fun i => Zs (φ i) / scalar (s (φ i)^2)) Z

end CriticalFeedback.Reflection
