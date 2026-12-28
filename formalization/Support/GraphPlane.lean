module

public import Support.Lists

/-! # All stacked minors and the shift-invariant limit, §§5–6 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation

/-- Ordered exterior coordinates. Permutations and repetitions introduce a
fixed common norm factor and zero coordinates, respectively. -/
abbrev Blade (r m : ℕ) := (Fin m → Fin r) → RPoly

def blade {r m : ℕ} (Y : Mat RPoly r m) : Blade r m :=
  fun I => (Y.submatrix I id).det

def mass {r m : ℕ} (w : Blade r m) : ℝ := Real.sqrt (∑ I, coeffNorm (w I)^2)

def scaledBlade {r m : ℕ} (w : Blade r m) : Blade r m :=
  fun I => C (mass w)⁻¹ * w I

def bladeLim {r m : ℕ} (k : ℕ) (w : ℕ → Blade r m) (z : Blade r m) : Prop :=
  ∀ I, PolyLimit k (fun j => w j I) (z I)

def represents {r m : ℕ} (w : Blade r m) (a : RPoly) (Y : Mat RF r m) : Prop :=
  ∀ I, embed (w I) = embed a * (Y.submatrix I id).det

def twist (q c : ℝ) (j : ℕ) (r : RF) := Bridge.subst (embed (φ q c j)) r

def shift (n : ℕ) : Mat RF n n :=
  Matrix.of fun i j => if i.val+1 = j.val then 1 else 0

def shiftBoth (N : ℕ) : Mat RF (N+N) (N+N) :=
  Matrix.of fun i j => if i.val+1 = j.val ∧ j.val ≠ N then 1 else 0

def shiftInto {N m : ℕ} (q c : ℝ) (Y : Mat RF (N+N) m) : Prop :=
  spanCols (shiftBoth N * Y) ≤ spanCols (Y.map (twist q c 1))

def stackLimit (d : Size) (q c : ℝ) (ε : ℕ → ℝ) (H : ℕ → Generators d.m)
    (ω : Blade (d.N+d.N) d.m) : Prop :=
  bladeLim d.L (fun i => scaledBlade (blade (fullStack d.N q c (ε i) (H i)))) ω

def StackRank : Prop :=
  ∀ d : Size, d.valid → ∀ (q c ε : ℝ) (H : Generators d.m),
    validQ q → 0 < ε → paired d.D d.dG H →
    let X₀ := fullStack d.N q c ε H
    let Y := X₀.map embed
    Frame Y ∧ 0 < mass (blade X₀) ∧
    (shiftBoth d.N + (algebraMap ℝ RF ε / embed (X - C c)) • (1 : Mat RF _ _)) * Y =
      (algebraMap ℝ RF ε / embed (X - C c)) • Y.map (twist q c 1)

def ExteriorCompactness : Prop :=
  ∀ d : Size, d.valid → ∀ (q c : ℝ) (ε : ℕ → ℝ) (H : ℕ → Generators d.m),
    validQ q → Tendsto ε atTop (𝓝[>] 0) →
    (∀ i, 0 < ε i ∧ paired d.D d.dG (H i)) →
    ∃ (ψ : ℕ → ℕ) (ω : Blade (d.N+d.N) d.m), StrictMono ψ ∧
      stackLimit d q c (ε ∘ ψ) (H ∘ ψ) ω ∧ mass ω = 1 ∧
      ∃ Y : Mat RF (d.N+d.N) d.m, Frame Y ∧ represents ω 1 Y ∧ shiftInto q c Y

/-- The m rows of the cover map applied to a general column stack.
The first block is read forward and the second in reverse. -/
def readStack (d : Size) (Y : Mat RF (d.N+d.N) d.m) : RF :=
  let get := fun (i : ℕ) (j : Fin d.m) =>
    if h : i < d.N + d.N then Bridge.subst cover (Y ⟨i,h⟩ j) else 0
  Bridge.t^(d.L-d.a) *
    (Matrix.of fun (i j : Fin d.m) =>
      let k := d.N + (d.m-1-i.val)
      get i.val j + algebraMap ℝ RF (sign i.val) *
        (Bridge.t * get k j + cover * ∑ s ∈ Finset.range (i.val/2), get (k+2*(s+1)) j)).det

def ResponseLimit : Prop :=
  ∀ d : Size, d.valid → ∀ (q c : ℝ) (ε : ℕ → ℝ) (H : ℕ → Generators d.m)
    (ω : Blade (d.N+d.N) d.m) (Y : Mat RF (d.N+d.N) d.m),
    validQ q → failure d q c ε H → stackLimit d q c ε H ω → represents ω 1 Y →
      ∃ ξ : ℝ, readStack d Y = algebraMap ℝ RF ξ * Bridge.t^d.n

structure Block where
  i : ℕ
  k : ℕ
  r : ℕ

def Block.ok (b : Block) (d : Size) : Prop := b.i + b.k + b.r = d.m

structure Graph where
  w : RPoly
  b : ℕ → RF
  ξ : ℝ

def anti (r : ℕ) (b : ℕ → RF) (q c : ℝ) (x y : ℕ) : RF :=
  if x+y < r then twist q c x (b (x+y)) else 0

def hankel (r : ℕ) (b : ℕ → RF) (q c : ℝ) : Mat RF r r :=
  Matrix.of fun x y => anti r b q c x.val y.val

/-- Columns indexed by the prefix with i first-list positions, then m−i
second-list positions in their original order. The middle block uses reversed
second-list indices in (6.2). -/
def graphFrame (d : Size) (l : Block) (q c : ℝ) (G : Graph) : Mat RF (d.N+d.N) d.m :=
  Matrix.of fun x y =>
    if x.val < d.N then
      if y.val < l.i then (if x.val = y.val then 1 else 0)
      else if l.i+l.k ≤ y.val ∧ l.i ≤ x.val ∧ x.val < l.i+l.r then
        algebraMap ℝ RF (sign l.i) * anti l.r G.b q c (x.val-l.i) (d.m-1-y.val)
      else 0
    else if l.i ≤ y.val ∧ x.val-d.N = y.val-l.i then 1 else 0

def minorGrade (d : Size) (l : Block) (q c : ℝ) (G : Graph) : Prop :=
  ∀ (j : ℕ) (I J : Fin j → Fin l.r), StrictMono I → StrictMono J →
    let x := (l.i : ℤ) + j - d.a
    let η := (∑ s, ((I s).val : ℤ)) + (∑ s, ((J s).val : ℤ)) - (j : ℤ)*(j-1 : ℤ)
    ∃ f : RPoly, grade (gradeBound d x η) f ∧
      embed f = embed G.w * ((hankel l.r G.b q c).submatrix I J).det

def diagSign (r : ℕ) : Mat RF r r :=
  Matrix.diagonal (fun i => algebraMap ℝ RF (sign i.val))

def subdiags (r parity : ℕ) : Mat RF r r :=
  Matrix.of fun i j => if j.val < i.val ∧ (i.val-j.val)%2 = parity then 1 else 0

def bigH (r : ℕ) (q c : ℝ) (G : Graph) : Mat RF r r :=
  diagSign r * hankel r G.b q c + Bridge.t • subdiags r 0

def liftedDet {r : ℕ} (H : Mat RF r r) : RF :=
  (Bridge.t • (1 : Mat RF r r) + H.map (Bridge.subst cover)).det

def exponentN (d : Size) (l : Block) := d.L + d.a + d.e - l.k

/-- Necessary graph equations. No condition ξ ≠ 0 is imposed. -/
def graphData (d : Size) (l : Block) (q c : ℝ) (G : Graph) : Prop :=
  l.ok d ∧ G.w ≠ 0 ∧ (0 < l.r → G.b (l.r-1) ≠ 0) ∧
  minorGrade d l q c G ∧
  pull G.w * liftedDet (bigH l.r q c G) = algebraMap ℝ RF G.ξ * Bridge.t^(exponentN d l)

def HankelShift : Prop :=
  ∀ (r : ℕ) (b : ℕ → RF) (q c : ℝ), validQ q →
    let M := hankel r b q c
    shift r * M = M.map (twist q c 1) * (shift r)ᵀ ∧
    (M.det ≠ 0 ↔ r = 0 ∨ b (r-1) ≠ 0)

def GraphPresentation : Prop :=
  ∀ d : Size, d.valid → ∀ (q c : ℝ) (ε : ℕ → ℝ) (H : ℕ → Generators d.m)
    (ω : Blade (d.N+d.N) d.m) (Y : Mat RF (d.N+d.N) d.m),
    validQ q → failure d q c ε H → stackLimit d q c ε H ω →
    Frame Y → represents ω 1 Y → shiftInto q c Y →
      ∃ (l : Block) (G : Graph), graphData d l q c G ∧
        represents ω G.w (graphFrame d l q c G) ∧
        spanCols Y = spanCols (graphFrame d l q c G)

end CriticalFeedback.Dilation
