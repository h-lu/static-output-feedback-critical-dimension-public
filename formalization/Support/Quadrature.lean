module

public import Support.Cofactor

/-! # Semicircle moments and the two surviving prefixes, §8 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation

def sc (F : RPoly) : ℝ := mean (fun y => (axis F y).re)

def Semicircle : Prop :=
  (∀ j : ℕ, (P j).Monic ∧ (P j).natDegree = j ∧
    IsCoprime (P j) (P (j+1)) ∧
    (∀ y, axis (P j) y = Complex.I^j * (((CriticalFeedback.S j).eval y : ℝ) : ℂ)) ∧
    (∀ F : RPoly, F.natDegree ≤ j → sc (P j * F) = sign j * F.coeff j) ∧
    (X^2+4) * derivative (P (j+1)) =
      C (j+1 : ℝ) * X * P (j+1) + C (2*(j+2 : ℝ)) * P j) ∧
  ∀ F : RPoly, F ≠ 0 → (∀ y, (axis F y).im = 0 ∧ 0 ≤ (axis F y).re) → 0 < sc F

def GaussianRule : Prop :=
  ∀ L : ℕ, 0 < L →
    ∃ y w : Fin L → ℝ, Function.Injective y ∧
      (∀ j, inside (y j) ∧ 0 < w j ∧ axis (P L) (y j) = 0) ∧
      (∀ z : ℂ, (P L).eval₂ Complex.ofRealHom z = 0 ↔ ∃ j, z = Complex.I * y j) ∧
      (∀ F : RPoly, F.natDegree ≤ 2*L-1 → sc F = ∑ j, w j * (axis F (y j)).re)

def termBound (d : Size) (l : Block) (j u : ℕ) : ℤ :=
  gradeBound d ((l.i : ℤ) + j - d.a) (2*(j : ℤ) + u)

/-- Two markers in the deleted corner. The outer variable counts signed
Hankel entries and the inner variable counts strict lower corrections.
Both minus signs include the sign from alternating with the target power. -/
def markedCorner (s : ℕ) (q c : ℝ) (G : Graph) : Polynomial (Polynomial RF) :=
  let M := lowerCorner (diagSign (s+1) * hankel (s+1) G.b q c)
  let T := subdiags s 0
  (Matrix.of fun i j =>
    (if i = j then 1 else 0) - X * C (C (M i j)) - C (X * C (T i j))).det

def termCoefficient (s : ℕ) (q c : ℝ) (G : Graph) (j u : ℕ) : RF :=
  twist q c 1 (embed G.w) * Bridge.t^u * ((markedCorner s q c G).coeff j).coeff u

/-- Terms grouped by minor order j and number u of strict lower corrections. -/
def TermExpansion : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℝ) (G : Graph), validQ q → graphData d l q c G →
      ∃ D : ℕ → ℕ → RPoly,
        (∀ j u, j+u ≤ s →
          embed (D j u) = termCoefficient s q c G j u ∧ grade (termBound d l j u) (D j u)) ∧
        (l.i = d.a → D 0 0 = G.w.comp (φ q c 1)) ∧
        coeffB s q c G = embed (C G.ξ *
          ∑ j ∈ Finset.range (s+1), ∑ u ∈ Finset.range (s+1-j),
            P (d.L+l.i+j+u-d.a) * D j u)

def BoundaryValues : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℝ) (G : Graph) (B : RPoly), validQ q → graphData d l q c G →
    embed B = coeffB s q c G →
      (l.i ≠ d.a → sc B = 0) ∧
      (l.i = d.a → G.w.coeff d.L = G.ξ ∧ B.natDegree ≤ 2*d.L ∧
        sc B = sign d.L * q^d.L * G.ξ^2 ∧ B.coeff (2*d.L) = q^d.L * G.ξ^2)

def BoundaryZeros : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℕ → ℝ) (G : ℕ → Graph) (Ω : ℕ → Blade (s+s) s) Z B,
    normalizedGraphs d l s q c G Ω Z → strictLimit d s q c G B →
      l.i = d.a ∧ (∀ᶠ j in atTop, (G j).ξ ≠ 0) ∧ 0 < sc B ∧
      (∃ ξ : ℝ, ξ ≠ 0 ∧ Tendsto (fun j => (G j).ξ) atTop (𝓝 ξ) ∧
        B.coeff (2*d.L) = sign d.L * ξ^2 ∧ sc B = ξ^2) ∧
      ∀ z : ℂ, (P d.L).eval₂ Complex.ofRealHom z = 0 →
        B.eval₂ Complex.ofRealHom z = 0

def noFirst (G : Graph) : Graph := {G with b := fun j => if j = 0 then 0 else G.b j}

def LastEntry : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℝ) (G : Graph), validQ q → graphData d l q c G →
      Bridge.subst cover (embed G.w * G.b 0) * liftedDet (lowerCorner (bigH (s+1) q c G)) =
        algebraMap ℝ RF G.ξ * Bridge.t^(exponentN d l) -
          pull G.w * liftedDet (bigH (s+1) q c (noFirst G))

def PivotLimit : Prop :=
  ∀ (d : Size) (l : Block) (s : ℕ), d.valid → l.r = s+1 → 1 ≤ s →
    ∀ (q c : ℕ → ℝ) (G : ℕ → Graph) (Ω : ℕ → Blade (s+s) s) Z B,
    normalizedGraphs d l s q c G Ω Z → strictLimit d s q c G B →
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j, ∀ i < l.r,
        ∃ f : RPoly, embed f = embed (G j).w * (G j).b i ∧ coeffNorm f ≤ C₀) ∧
      ∃ ξ : ℝ, ξ ≠ 0 ∧ PolyLimit d.L (fun j => (G j).w) (C ξ * P d.L)

def simpleSeparated (q c : ℝ) (w : RPoly) : Prop :=
  Squarefree (w.map Complex.ofRealHom) ∧
  ∀ z : ℂ, w.eval₂ Complex.ofRealHom z = 0 →
    w.eval₂ Complex.ofRealHom (c + q*(z-c)) = 0 → z = c

def RootSeparation : Prop :=
  ∀ (L : ℕ) (ξ : ℝ) (q c : ℕ → ℝ) (w : ℕ → RPoly), 0 < L → ξ ≠ 0 →
    approach q c → PolyLimit L w (C ξ * P L) →
    ∀ᶠ i in atTop, (w i).natDegree = L ∧ simpleSeparated (q i) (c i) (w i)

/-- A possible pole at c also has to be excluded by two-by-two minors. -/
def RemovePoles : Prop :=
  ∀ (d : Size) (l : Block), d.valid → l.ok d → 2 ≤ l.r → l.i = d.a →
    ∀ (q c : ℝ) (G : Graph), validQ q → minorGrade d l q c G →
      G.w.natDegree = d.L → simpleSeparated q c G.w →
      ∀ i : ℕ, 1 ≤ i → i < l.r → G.b i = 0

def LargeGraphs : Prop :=
  ∀ d : Size, d.valid → ∃ r : ℝ, 0 < r ∧
    ∀ (q c : ℝ) (l : Block) (G : Graph), validQ q → |q+1| < r → |c| < r →
      graphData d l q c G → l.r < 2

def SmallGraphs : Prop :=
  ∀ (d : Size) (l : Block) (q c : ℝ) (G : Graph), d.valid → validQ q →
    graphData d l q c G → l.r < 2 →
      l.r = 1 ∧ l.i = d.a ∧ l.k = d.g ∧ G.ξ ≠ 0 ∧
      G.w = C G.ξ * P d.L ∧ embed G.w * G.b 0 = embed (C G.ξ * P (d.L-1))

def SurvivingPrefixes : Prop :=
  ∀ (d : Size) (l : Block) (q c : ℝ) (G : Graph), d.valid → validQ q →
    graphData d l q c G → l.r = 1 →
    ∀ (ε : ℕ → ℝ) (H : ℕ → Generators d.m) (ω : Blade (d.N+d.N) d.m),
      failure d q c ε H → stackLimit d q c ε H ω →
      represents ω G.w (graphFrame d l q c G) → adjacentLimit d q c H

end CriticalFeedback.Dilation
