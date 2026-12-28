module

public import Support.GraphPlane

/-! # The cofactor and the reflected plane, §§6–7 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation

def lowerCorner {s : ℕ} (H : Mat RF (s+1) (s+1)) : Mat RF s s :=
  H.submatrix Fin.succ Fin.succ

def shortA (s : ℕ) (q c : ℝ) (G : Graph) : Mat RF s s :=
  diagSign s * hankel s (fun j => G.b (j+1)) q c + Bridge.t • subdiags s 1

def sharpA (s : ℕ) (q c : ℝ) (G : Graph) : Mat RF s s :=
  (shortA s q c G).map (twist q c 1) -
    (Bridge.t + embed (φ q c 1)) • subdiags s 1

def pairValue (x y : RF) : RF :=
  Bridge.subst cover x + Bridge.t * Bridge.subst cover y

def DoubleCover : Prop :=
  (∀ z : RF, z^2 ≠ Bridge.t^2 + 4) ∧
  (∀ f : RF, ∃! z : RF × RF, f = pairValue z.1 z.2) ∧
  (∀ j : ℕ, Bridge.t^(j+1) = pull (P (j+1)) + Bridge.t⁻¹ * pull (P j)) ∧
  ∀ (i j : ℕ) (a b c d : RF), i < j →
    Bridge.t^i = pairValue a b → Bridge.t^j = pairValue c d →
    a*d - b*c = algebraMap ℝ RF (sign i) * embed (P (j-i-1))

/-- (6.5)–(6.6). The identity includes singular matrices. -/
def Cofactor : Prop :=
  ∀ (s : ℕ) (q c : ℝ) (G : Graph), validQ q →
    let H := bigH (s+1) q c G
    ∀ z₀ z₁ d₀ d₁ : RF, liftedDet (lowerCorner H) = pairValue z₀ z₁ →
      liftedDet H = pairValue d₀ d₁ →
      let R := z₀*d₁ - z₁*d₀
      R = (lowerCorner (H^2 + Bridge.t • H - 1)).det ∧
      R = algebraMap ℝ RF (sign s) * (1 + sharpA s q c G * shortA s q c G).det

def coeffB (s : ℕ) (q c : ℝ) (G : Graph) : RF :=
  embed G.w * twist q c 1 (embed G.w) * (1 + sharpA s q c G * shortA s q c G).det

def omegaGraph (s : ℕ) (q c : ℝ) (G : Graph) : Mat RF (s+s) s :=
  stack 1 (shortA s q c G)

def omegaRep (s : ℕ) (q c : ℝ) (G : Graph) (Ω : Blade (s+s) s) : Prop :=
  represents Ω G.w (omegaGraph s q c G)

def CofactorGrades : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℝ) (G : Graph), validQ q → graphData d l q c G →
      (∃ Ω, omegaRep s q c G Ω ∧ 0 < mass Ω ∧ ∀ I, (Ω I).natDegree ≤ d.L+s) ∧
      ∃ B : RPoly, B.natDegree ≤ 2*(d.L+s) ∧ embed B = coeffB s q c G

def axis (f : RPoly) (y : ℝ) := f.eval₂ Complex.ofRealHom (Complex.I * y)

def flipRat (f : RF) := Bridge.subst (-Bridge.t) f

def reflectedMatrix (s : ℕ) (b : ℕ → RF) : Mat RF s s :=
  diagSign s * hankel s b (-1) 0 + Bridge.t • subdiags s 1

/-- The infinite extension acts by a finite sum in every row. -/
def extension (s : ℕ) (b : ℕ → RF) (i j : ℕ) : RF :=
  algebraMap ℝ RF (sign i) * anti s b (-1) 0 i j +
    if j < i ∧ (i-j)%2 = 1 then Bridge.t else 0

def ShiftIdentities : Prop :=
  ∀ (s : ℕ) (b : ℕ → RF) (i j : ℕ),
    extension s b (i+1) j + flipRat (extension s b i (j+1)) =
      if i = j then Bridge.t else 0

/-- Lemma 7.1, including empty matrices and zero last antidiagonals. -/
def ShiftObstruction : Prop :=
  ∀ (s : ℕ) (b : ℕ → RF),
    let A := reflectedMatrix s b
    (1 + A.map flipRat * A).det ≠ 0 ∧
    ∀ x y : Fin s → RF, A.mulVec x = y → (A.map flipRat).mulVec y = -x → x = 0 ∧ y = 0

def Nullity : Prop :=
  ∀ (s : ℕ) (A : Mat ℂ s s),
    let W := 1 + A.map star * A
    W.det.im = 0 ∧ 0 ≤ W.det.re ∧ Even (Module.finrank ℂ (LinearMap.ker W.toLin'))

def approach (q c : ℕ → ℝ) : Prop :=
  (∀ j, validQ (q j)) ∧ Tendsto q atTop (𝓝 (-1)) ∧ Tendsto c atTop (𝓝 0)

def scaleGraph (a : ℝ) (G : Graph) : Graph :=
  ⟨C a * G.w, G.b, a * G.ξ⟩

def normalizedGraphs (d : Size) (l : Block) (s : ℕ) (q c : ℕ → ℝ) (G : ℕ → Graph)
    (Ω : ℕ → Blade (s+s) s) (Z : Blade (s+s) s) : Prop :=
  approach q c ∧ (∀ j, graphData d l (q j) (c j) (G j) ∧
    omegaRep s (q j) (c j) (G j) (Ω j) ∧ mass (Ω j) = 1) ∧
    bladeLim (d.L+s) Ω Z

def NormalizeCofactor : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℕ → ℝ) (G : ℕ → Graph), approach q c →
      (∀ j, graphData d l (q j) (c j) (G j)) →
      ∃ (ψ : ℕ → ℕ) (a : ℕ → ℝ) (Ω : ℕ → Blade (s+s) s) (Z : Blade (s+s) s),
        StrictMono ψ ∧ (∀ j, 0 < a j) ∧
        normalizedGraphs d l s (q ∘ ψ) (c ∘ ψ) (fun j => scaleGraph (a j) (G (ψ j))) Ω Z

/-- Rotate the reflected subspace without assuming that it remains a graph. -/
def rotate {s : ℕ} (Y : Mat RF (s+s) s) : Mat RF (s+s) s :=
  stack (-(lower Y).map flipRat) ((upper Y).map flipRat)

def adjust {s : ℕ} (Y : Mat RF (s+s) s) : Mat RF (s+s) s :=
  stack (upper Y) (diagSign s * (lower Y - Bridge.t • (subdiags s 1 * upper Y)))

/-- Columns in the (x,z) coordinates of §7. The first i columns are pure z,
the last k are pure x. The middle block may have length zero. -/
def middle (s : ℕ) (l : Block) (b : ℕ → RF) : Mat RF (s+s) s :=
  stack (Matrix.of fun (i j : Fin s) => if l.i ≤ j.val ∧ i = j then 1 else 0)
    (Matrix.of fun (i j : Fin s) =>
      if j.val < l.i then (if i = j then 1 else 0)
      else if l.i ≤ i.val then anti l.r b (-1) 0 (i.val-l.i) (j.val-l.i)
      else 0)

def MiddleBlock : Prop :=
  ∀ (s : ℕ) (Y : Mat RF (s+s) s), Frame Y →
    let U := adjust Y
    spanCols (stack ((shift s)ᵀ * upper U) (shift s * lower U)) ≤ spanCols (U.map flipRat) →
      (∃ (l : Block) (b : ℕ → RF),
        l.i + l.r + l.k = s ∧ (0 < l.r → b (l.r-1) ≠ 0) ∧
        spanCols U = spanCols (middle s l b)) ∧
      Disjoint (spanCols Y) (spanCols (rotate Y))

def ReflectedPlane : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℕ → ℝ) (G : ℕ → Graph) (Ω : ℕ → Blade (s+s) s) Z,
      normalizedGraphs d l s q c G Ω Z →
      mass Z = 1 ∧ ∃ Y : Mat RF (s+s) s, Frame Y ∧ represents Z 1 Y ∧
        (let U := adjust Y
         spanCols (stack ((shift s)ᵀ * upper U) (shift s * lower U)) ≤
           spanCols (U.map flipRat)) ∧
        Disjoint (spanCols Y) (spanCols (rotate Y))

def strictLimit (d : Size) (s : ℕ) (q c : ℕ → ℝ) (G : ℕ → Graph) (B : RPoly) : Prop :=
  (∃ F : ℕ → RPoly, (∀ i, embed (F i) = coeffB s (q i) (c i) (G i)) ∧
    PolyLimit (2*(d.L+s)) F B) ∧ B ≠ 0 ∧ ∀ y : ℝ, (axis B y).im = 0 ∧ 0 ≤ (axis B y).re

def StrictLimit : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℕ → ℝ) (G : ℕ → Graph) (Ω : ℕ → Blade (s+s) s) Z,
      normalizedGraphs d l s q c G Ω Z →
      ∃ B, strictLimit d s q c G B ∧
        ∀ Y : Mat RF (s+s) s, Frame Y → represents Z 1 Y →
          embed B = (beside Y (rotate Y)).det

end CriticalFeedback.Dilation
