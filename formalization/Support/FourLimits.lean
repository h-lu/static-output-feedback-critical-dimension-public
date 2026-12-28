module

public import Support.TraceBounds

/-! Lemma 6.1 and the dominant-minor argument. All norms are coefficient norms. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology Asymptotics

namespace CriticalFeedback.Four

structure Family (p : ℕ) where
  Y : ℕ → Frame3 p
  R : ℕ → Rows
  s : ℕ → ℝ
  c : ℕ → ℝ

namespace Family
variable {p : ℕ} (w : Family p)

def sub (φ : ℕ → ℕ) : Family p := ⟨w.Y ∘ φ, w.R ∘ φ, w.s ∘ φ, w.c ∘ φ⟩
def ε (n : ℕ) : ℝ := (w.s n)^2
def δ (n : ℕ) : ℝ := delta (w.R n)
def γ (n : ℕ) : ℝ := gamma (w.R n)
def d (n : ℕ) : ℝ := max (w.δ n) (w.ε n)
def q (n : ℕ) : ℝ := qnorm (w.Y n) (w.R n)
def qt (n : ℕ) : ℝ := tildeNorm (w.Y n) (w.s n) (w.R n)
def L (n : ℕ) : Row := targetTrace (w.Y n) (shift p (w.s n))
def T (i n : ℕ) : Row := term (w.Y n) i
def normalized (r : ℕ → ℝ) (n : ℕ) : Row := fun j => C (w.c n / r n) * w.L n j

def Normal (a : ℕ) : Prop :=
  Tendsto w.s atTop (𝓝[>] 0) ∧
    ∀ n, 0 < w.s n ∧ w.Y n ∈ stiefel 3 (3+p) ∧ presentation a p (w.Y n) (w.R n)

def BadSequence (a : ℕ) : Prop :=
  w.Normal a ∧ ∀ n, bad (w.Y n) (w.ε n) (shift p (w.s n)) (w.c n)

def limits (a : ℕ) (R : Rows) : Prop :=
  (∀ i, polyRowLimit (grades a p i) (fun n => w.R n i) (R i)) ∧
    ∃ Y ∈ stiefel 3 (3+p), Tendsto w.Y atTop (𝓝 Y) ∧ presentation a p Y R

def scale (n : ℕ) := w.ε n * w.d n ^ 2
def largeScale (n : ℕ) := w.ε n * w.δ n ^ 2
def smallScale (n : ℕ) := w.ε n ^ 3

def Dominant : Prop := Tendsto (fun n => w.δ n / w.ε n) atTop atTop
def Small : Prop := IsBigO atTop w.δ w.ε

end Family

/-- Estimates (6.5) and (6.9) also apply independently of a target identity. -/
def MinorBounds : Prop :=
  ∀ (a p : ℕ) (w : Family p), first a p ∨ second a p → w.Normal a →
    OnSheets (fun u => ∀ j,
      IsBigO atTop (fun n => variation (w.Y n) 0 u j) (fun n => w.δ n ^ 2) ∧
      IsBigO atTop (fun n => variation (w.Y n) 1 u j) w.δ ∧
      IsBigO atTop (fun n => variation (w.Y n) 2 u j) w.δ) ∧
    IsBigO atTop (fun n => rowNorm (w.T 1 n)) (fun n => w.δ n ^ 2) ∧
    IsBigO atTop (fun n => rowNorm (w.T 2 n)) w.δ ∧
    IsBigO atTop w.γ (fun n => w.δ n * w.qt n)

/-- Lemma 6.1. No c ≠ 0, δ ≠ 0 or quantitative rate for s is required. -/
def SizeBounds : Prop :=
  ∀ (a p : ℕ) (w : Family p), first a p ∨ second a p → w.BadSequence a →
    IsBigO atTop w.γ (fun n => |w.c n| + w.ε n * w.d n) ∧
    IsBigO atTop w.c (fun n => w.s n * w.d n * Real.sqrt (w.d n)) ∧
    IsBigO atTop (fun n => |w.c n| * w.qt n) w.scale ∧
    IsLittleO atTop (fun n => |w.c n| * (w.ε n * w.q n + w.s n ^ 3)) w.scale ∧
    IsBigO atTop w.c (fun n => w.d n * (w.qt n + w.ε n)) ∧
    IsBigO atTop (fun n => |w.c n| * w.qt n) (fun n => w.scale n + |w.c n| * w.s n^3) ∧
    IsBigO atTop (fun n => rowNorm (w.normalized w.scale n)) (fun _ => (1 : ℝ)) ∧
    ∀ (φ : ℕ → ℕ) (k : ℕ) (L : Row), StrictMono φ →
      polyRowLimit k (w.normalized w.scale ∘ φ) L → orthogonalRow (testBound a p) L

/-- Compactness of normalized frames and the exhaustive scale split. -/
def Dichotomy : Prop :=
  ∀ (a p : ℕ) (w : Family p), first a p ∨ second a p → w.Normal a →
    ∃ (φ : ℕ → ℕ) (R : Rows), StrictMono φ ∧ (w.sub φ).limits a R ∧
      ((w.sub φ).Dominant ∨ (w.sub φ).Small)

def Profile (R : Rows) (L v : Row) (θ : ℝ → ℝ) : Prop :=
  Primitive v ∧ cross v (rowDeriv v) ≠ 0 ∧ (∀ i, dot (R i) v = 0) ∧
  StrictSign θ ∧ L ≠ 0 ∧
  OnSheets (fun u => evalRow L u = θ u • evalRow (cross v (rowDeriv v)) u)

def DominantLimit : Prop :=
  ∀ (a p : ℕ) (w : Family p) (R : Rows),
    first a p ∨ second a p → w.BadSequence a → w.Dominant → w.limits a R →
    IsLittleO atTop w.c (fun n => w.δ n ^ 2) ∧
    IsLittleO atTop w.γ (fun n => w.δ n ^ 2) ∧
    ∃ (φ : ℕ → ℕ) (k : ℕ) (L v : Row) (θ : ℝ → ℝ),
      StrictMono φ ∧ polyRowLimit k (w.normalized w.largeScale ∘ φ) L ∧
      polyRowLimit k (fun n j => C ((w.δ (φ n)^2)⁻¹) * w.T 1 (φ n) j) L ∧
      orthogonalRow (testBound a p) L ∧ Profile R L v θ ∧
      (second a p → rowBound (2*a-1) v)

/-- (6.12) is useful even away from a sequence with an excluded target. -/
def DerivativeTest : Prop :=
  ∀ (b : ℕ) (A L v : Row) (θ : ℝ → ℝ),
    1 ≤ b → rowBound b A → dot A v = 0 → orthogonalRow (2*b-2) L →
    StrictSign θ →
    OnSheets (fun u => evalRow L u = θ u • evalRow (cross v (rowDeriv v)) u) →
    OnSheets (fun u => (dot L (cross A (rowDeriv A))).eval u =
      θ u * (dot v (rowDeriv A)).eval u ^ 2) ∧
    (∀ i, dot (fun j => C ((A j).coeff i)) v = 0)

def movingTest (R : Rows) : Row := rowDeriv (cross (R 0) (R 3))

def MovingBounds : Prop :=
  ∀ (a p : ℕ) (w : Family p), second a p → w.Normal a → w.Dominant →
    IsLittleO atTop w.γ (fun n => w.δ n ^ 2) →
    (∀ n, moment (dot (targetTrace (w.Y n) 0) (movingTest (w.R n))) = 0) ∧
    coeffO atTop (fun n => dot (w.T 1 n) (movingTest (w.R n))) (fun n => w.δ n * w.γ n)

def DominantExclusion : Prop :=
  ∀ (a p : ℕ) (w : Family p), first a p ∨ second a p → w.Normal a → w.Dominant →
    ∃ n, ¬ bad (w.Y n) (w.ε n) (shift p (w.s n)) (w.c n)


def ratio {p : ℕ} (w : Family p) (r i : Fin 4) (k : Fin 3) (n : ℕ) (u : ℝ) : ℂ :=
  values (w.Y n) u i k / Complex.ofReal ((w.R n r k).eval u)

def residual {p : ℕ} (w : Family p) (r i : Fin 4) (k j : Fin 3) (n : ℕ) (u : ℝ) : ℂ :=
  values (w.Y n) u i j - ratio w r i k n u * Complex.ofReal ((w.R n r j).eval u)

/-- (6.8) in unscaled form. The bound forces exact vanishing for δ=0
at every sufficiently late index where that occurs. -/
def PivotBounds : Prop :=
  ∀ (a p : ℕ) (w : Family p) (R : Rows) (r : Fin 4) (k : Fin 3),
    first a p ∨ second a p → w.Normal a → w.limits a R → R r k ≠ 0 →
    OnSheets (fun u => ∀ i j,
      IsBigO atTop (fun n => residual w r i k j n u) w.δ ∧
      IsBigO atTop (fun n => deriv (residual w r i k j n) u) w.δ ∧
      IsBigO atTop (fun n => deriv (deriv (residual w r i k j n)) u) w.δ)

end CriticalFeedback.Four
