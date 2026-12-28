module

public import Support.Displacement

/-! # Parity scaling and endpoints in §12 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

def xDef (d : Size) := ell d - (layout d).H
def yDef (d : Size) := ell d - (layout d).H'
def nA (s : Lists) := s.f/2
def nB (s : Lists) := (s.f-1)/2
def nC (s : Lists) := s.g/2
def nD (s : Lists) := (s.g+1)/2

def GradeTable : Prop :=
  ∀ d : Size, d.valid → d.moving →
    let s := layout d
    let x := xDef d
    let y := yDef d
    s.H+x = ell d ∧ s.H'+y = ell d ∧ 1 ≤ y ∧
    (Even s.h → y = x+1) ∧ (Odd s.h → y = x) ∧
    s.ΔF = (x:ℤ)+y-1 ∧ s.ΔG = (x:ℤ)+y-lam d ∧
    s.h+x+y = 2*ell d+1 ∧ s.j₀+2*x+2*y = 2*ell d ∧
    s.w₀+1 = s.j₀+lam d ∧ s.w₀ < 2*ell d ∧
    (d.typeO → x = (d.b-d.a)/2 ∧ y = (d.b-d.a)/2+1) ∧
    (d.typeM → x = (d.b-d.a+1)/2 ∧ y = (d.b-d.a)/2+1) ∧
    (d.typeN → x = (d.a-d.b)/2 ∧ y = (d.a-d.b+1)/2)

structure FourRows (n : ℕ) where
  A : Vec n
  B : Vec n
  C : Vec n
  D : Vec n

def Xe (s : Lists) (q : ℝ) (x : Sample s) :=
  scaleV (C (δ q ^ nA s)) (part 0 x.rows.F)
def Xo (s : Lists) (q : ℝ) (x : Sample s) :=
  scaleV (C (δ q ^ nB s)) (part 1 x.rows.F)
def Ze (s : Lists) (q : ℝ) (x : Sample s) :=
  scaleV (C (δ q ^ nD s)) (part 0 x.rows.G)
def Zo (s : Lists) (q : ℝ) (x : Sample s) :=
  scaleV (C (δ q ^ nC s)) (part 1 x.rows.G)

def rowTable (s : Lists) (q : ℝ) (x : Sample s) : FourRows s.n :=
  let r := nA s
  let t := nC s
  ⟨if s.f%2 = 0 then scaleV (C (2^r)) (Xe s q x) else scaleV (C (-(2^(r+1)))) (Xo s q x),
   scaleV (C (2^(r+1))) (if s.f%2 = 0 then Xo s q x else Xe s q x),
   if s.g%2 = 0 then scaleV (C (2^t)) (Ze s q x) else scaleV (C (-(2^(t+1)))) (Zo s q x),
   scaleV (C (2^t)) (if s.g%2 = 0 then Zo s q x else Ze s q x)⟩

def rowGrades (d : Size) (Y : FourRows (layout d).n) : Prop :=
  let s := layout d
  gradeV (2*(nA s:ℤ)+xDef d) Y.A ∧ gradeV (2*(nB s:ℤ)+yDef d) Y.B ∧
  gradeV (2*(nC s:ℤ)+xDef d) Y.C ∧ gradeV (2*(nD s:ℤ)+yDef d-1-lam d) Y.D

def action {n : ℕ} (q : ℝ) (p : RPoly) (Y : Vec n) : Vec n :=
  fun i => ∑ j ∈ Finset.range (p.natDegree+1), C (p.coeff j) * step q Y j i

def ψ (j : ℕ) : RPoly := (X^2-1)^j

def plus (f : ℕ) : RPoly :=
  if f%2 = 0 then X*(X-1)*ψ (f/2-1) else X*ψ (f/2)

def SymbolAction : Prop :=
  (∀ (n : ℕ) (q : ℝ) (p : RPoly) (Y : Vec n) (i : Fin n) (k : ℕ),
    (action q p Y i).coeff k = p.eval (q^k) * (Y i).coeff k) ∧
  (∀ k : ℕ,
    Tendsto (fun q : ℝ => (q^(2*k)-1)/δ q) (𝓝[≠] (-1)) (𝓝 (k:ℝ)) ∧
    (Even k → Tendsto (fun q : ℝ => (q^k-1)/δ q) (𝓝[≠] (-1)) (𝓝 ((k:ℝ)/2))) ∧
    (Odd k → Tendsto (fun q : ℝ => q^k-1) (𝓝 (-1)) (𝓝 (-2)))) ∧
  ∀ (s : Lists) (q : ℝ) (x : Sample s), s.valid → validQ q → sampleAt s q x →
    let U := covector s q x
    (∀ p : RPoly, p.natDegree ≤ s.f →
      applyV U (action q p x.rows.F) = C (p.coeff s.f) * C x.α * X^s.f * x.J) ∧
    (∀ p : RPoly, p.natDegree ≤ s.g →
      applyV U (action q p x.rows.G) = C (p.coeff s.g) * C x.β * X^s.g * x.W)

def rowsLimit (s : Lists) (Y : ℕ → FourRows s.n) (Z : FourRows s.n) : Prop :=
  vlim s.dF (fun j => (Y j).A) Z.A ∧ vlim s.dF (fun j => (Y j).B) Z.B ∧
  vlim s.dG (fun j => (Y j).C) Z.C ∧ vlim s.dG (fun j => (Y j).D) Z.D

structure Values (s : Lists) where
  U : Vec s.n
  rows : FourRows s.n
  α : ℝ
  β : ℝ

def limits (s : Lists) (a : ℕ → Values s) (v : Values s) : Prop :=
  vlim s.h (fun j => (a j).U) v.U ∧ rowsLimit s (fun j => (a j).rows) v.rows ∧
  Tendsto (fun j => (a j).α) atTop (𝓝 v.α) ∧ Tendsto (fun j => (a j).β) atTop (𝓝 v.β)

def valuesAt (s : Lists) (q : ℝ) (x : Sample s) : Values s :=
  ⟨covector s q x, rowTable s q x, x.α, x.β⟩

/-- In the first normalization both pairs of parity rows have unit norm.
The second normalization is used only after proving survival of α and β. -/
def prepared (s : Lists) (q : ℝ) (unit : Bool) (x : Sample s) : Prop :=
  isometry (covector s q x) ∧
    if unit then
      normV (Xe s q x)^2 + normV (Xo s q x)^2 = 1 ∧
      normV (Ze s q x)^2 + normV (Zo s q x)^2 = 1
    else x.α = 1 ∧ x.β = 1

structure FirstData (s : Lists) where
  v : Values s
  MJ : Form s.n
  MW : Form s.n

def first (d : Size) (γ q : ℝ) (unit : Bool) (a : FirstData (layout d)) : Prop :=
  let s := layout d
  validQ q ∧ ∃ x : ℕ → Sample s,
    tendsTo s q (J d (center γ q)) (W d (center γ q)) x ∧
    (∀ j, prepared s q unit (x j)) ∧ limits s (fun j => valuesAt s q (x j)) a.v ∧
    mlim s.j₀ (fun j => MJ s q (x j)) a.MJ ∧ mlim s.w₀ (fun j => MW s q (x j)) a.MW

structure SecondData (s : Lists) where
  v : Values s
  J₀ : Form s.n
  W₀ : Form s.n
  J₁ : Form s.n
  W₁ : Form s.n

def along (d : Size) (γ : ℝ) (unit : Bool) (q : ℕ → ℝ)
    (a : ℕ → FirstData (layout d)) (z : SecondData (layout d)) : Prop :=
  let s := layout d
  Tendsto q atTop (𝓝 (-1)) ∧ (∀ j, first d γ (q j) unit (a j)) ∧
  limits s (fun j => (a j).v) z.v ∧
  mlim s.j₀ (fun j => mpart 0 (a j).MJ) z.J₀ ∧
  mlim s.w₀ (fun j => mpart (lam d) (a j).MW) z.W₀ ∧
  mlim s.j₀ (fun j => scaleM (C (δ (q j))⁻¹) (mpart 1 (a j).MJ)) z.J₁ ∧
  mlim s.w₀ (fun j => scaleM (C (δ (q j))⁻¹) (mpart (1-lam d) (a j).MW)) z.W₁

def second (d : Size) (γ : ℝ) (unit : Bool) (z : SecondData (layout d)) : Prop :=
  ∃ q a, along d γ unit q a z

def SmallParts : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ : ℝ,
    ∃ C₀ r : ℝ, 0 < C₀ ∧ 0 < r ∧ ∀ (q : ℝ) (u : Bool) (a : FirstData (layout d)),
      |q+1| < r → first d γ q u a →
      normM a.MJ + normM a.MW ≤ C₀ ∧
      normM (mpart 1 a.MJ) + normM (mpart (1-lam d) a.MW) ≤ C₀ * |δ q| ∧
      (u = true → |a.v.α| + |a.v.β| ≤ C₀)

def FirstLimits : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ : ℝ,
    ∃ r : ℝ, 0 < r ∧ ∀ q : ℝ, validQ q → |q+1| < r →
      simultaneous (layout d) q (J d (center γ q)) (W d (center γ q)) →
      ∃ a, first d γ q true a

def SecondLimits : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ γ : ℝ, bad d γ → ∃ z, second d γ true z

end CriticalFeedback.Dilation.Move
