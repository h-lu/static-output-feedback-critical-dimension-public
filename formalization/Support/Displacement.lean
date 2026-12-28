module

public import Support.Centered

/-! # Movement of the dilation center and changes of lists, §11 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

/-- These formulas are used under Size.moving. Type O is the only odd m.
Type M is the mixed case with a ≤ b and takes the inverse multiplier. -/
def layout (d : Size) : Lists :=
  if d.e = 1 then ⟨d.a, d.a, d.D, d.D⟩
  else if d.a ≤ d.b then ⟨d.a, d.a-1, d.D, d.D-1⟩
  else ⟨d.b, d.b, d.D-1, d.D⟩

def theta (d : Size) (q : ℝ) := if d.e = 0 ∧ d.a ≤ d.b then q⁻¹ else q
def center (γ q : ℝ) := γ * δ q
def ell (d : Size) := d.L/2
def lam (d : Size) := 2*ell d+1-d.L

def J (d : Size) (c : ℝ) : RPoly :=
  if d.e = 1 then (P d.L).comp (X+C c)
  else reflect (d.L-1) ((P (d.L-1)).comp (X+C c))

def W (d : Size) (c : ℝ) : RPoly :=
  if d.e = 1 then (P (d.L-1)).comp (X+C c)
  else -reflect d.L ((P d.L).comp (X+C c))

def E (d : Size) := evenPart (J d 0)
def Q (d : Size) := parity (lam d) (W d 0)
def K (d : Size) : RPoly :=
  if d.e = 1 then 2 * derivative (E d)
  else C ((2:ℝ)*ell d) * E d - 2 * X * derivative (E d)

def dotW (d : Size) : RPoly :=
  if d.e = 1 then derivative (P (d.L-1)) else -reflect d.L (derivative (P d.L))

def weightP (d : Size) : RPoly := if d.e = 1 then X+4 else -1-4*X
def starNode (d : Size) : ℝ := if d.e = 1 then -4 else -1/4
def κ (d : Size) : ℝ := if d.e = 1 then 2*((d.L:ℝ)+1) else 2*d.L
def pVal (d : Size) (w : ℝ) := (Q d).eval w / (derivative (E d)).eval w

def nodes (d : Size) (w : Fin (ell d) → ℝ) : Prop :=
  Function.Injective w ∧ ∀ i, (E d).eval (w i) = 0

def momentAt (d : Size) (w : Fin (ell d) → ℝ) (T : RPoly) : ℝ :=
  ∑ i, T.eval (w i) / ((derivative (E d)).eval (w i) * (Q d).eval (w i))

def ChoiceGrades : Prop :=
  ∀ d : Size, d.valid → d.moving →
    let s := layout d
    s.valid ∧ (d.typeO → 2 ≤ s.g ∧ s.n = d.m) ∧
    (d.typeM → s.n = d.m) ∧ (d.typeN → s.n = d.p) ∧
    lam d = d.e ∧ 2 ≤ ell d ∧ s.jGrade = 2*ell d ∧ s.wGrade = d.L ∧
    ∀ c, grade s.jGrade (J d c) ∧ grade s.wGrade (W d c) ∧ J d c ≠ 0 ∧ W d c ≠ 0

def evalBlock (D k : ℕ) (θ : ℝ) : Mat RF k (D+1) :=
  Matrix.of fun j i => algebraMap ℝ RF (θ^(j.val*i.val)) * Bridge.t^i.val

def lagrange (D : ℕ) (θ : ℝ) (i : Fin (D+1)) : ℝ :=
  (∏ j : Fin (D+1), if j = i then 1 else θ^i.val - θ^j.val)⁻¹

def kernelBlock (D k : ℕ) (θ : ℝ) : Mat RF (D+1) (D+1-k) :=
  Matrix.of fun i s =>
    algebraMap ℝ RF (lagrange D θ i * θ^(s.val*i.val)) * Bridge.t^(D-i.val)

def ComplementKernel : Prop :=
  ∀ (D k : ℕ) (θ : ℝ), k ≤ D+1 → validQ θ →
    (∀ i, lagrange D θ i ≠ 0) ∧
    Frame (kernelBlock D k θ) ∧
    spanCols (kernelBlock D k θ) = LinearMap.ker (evalBlock D k θ).toLin' ∧
    ∀ I : Finset (Fin (D+1)), I.card = k →
      (∑ i ∈ I, i.val) - Nat.choose k 2 =
      (∑ i ∈ Iᶜ, (D-i.val)) - Nat.choose (D+1-k) 2

def recenter {n : ℕ} (H : Generators n) (c : ℝ) : Generators n :=
  ⟨fun j => (H.F j).comp (X+C c), fun j => (H.G j).comp (X+C c)⟩

def centeredColumns (d : Size) (c : ℝ) (H : Generators d.m) :=
  stack (coefficients d.D (recenter H c).F) (coefficients d.dG (recenter H c).G)

/-- After the two reversals, only the Lagrange weights and block exchange
remain. Both determinants use the same real orthogonal complement Z. -/
def complementary (d : Size) (q : ℝ)
    (Z : Mat ℝ (d.D+1+(d.dG+1)) (layout d).n) : Generators (layout d).n :=
  ⟨fun j => ∑ i : Fin (d.dG+1), monomial i.val
      (lagrange d.dG q i * Z (Fin.natAdd (d.D+1) i) j),
   fun j => ∑ i : Fin (d.D+1), monomial i.val
      (lagrange d.D q i * Z (Fin.castAdd (d.dG+1) i) j)⟩

def ComplementaryFrame : Prop :=
  ∀ (d : Size) (q c : ℝ) (H : Generators d.m), d.valid → d.typeN → validQ q →
    paired d.D d.dG H →
    let s := layout d
    ∃ Z : Mat ℝ (d.D+1+(d.dG+1)) s.n, Frame Z ∧
      spanCols Z = LinearMap.ker (centeredColumns d c H)ᵀ.toLin' ∧
      let T := complementary d q Z
      paired s.dF s.dG T ∧
      ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
        prefixPoly (s.f+1) s.g q 0 T =
          C α * reflect (d.L-1) ((Jdet d q c H).comp (X+C c)) ∧
        prefixPoly s.f (s.g+1) q 0 T =
          C β * reflect d.L ((Wdet d q c H).comp (X+C c))

def ChangeLists : Prop :=
  ∀ d : Size, d.valid → d.moving → ∀ q c : ℝ, validQ q →
    adjacent d (theta d q) c → simultaneous (layout d) q (J d c) (W d c)

def TargetDerivative : Prop :=
  ∀ d : Size, d.valid → d.moving →
    J d 0 = sqSub (E d) ∧ W d 0 = X^(lam d) * sqSub (Q d) ∧
    IsCoprime (J d 0) (W d 0) ∧
    Converges (𝓝[≠] (0 : ℝ)) d.L (fun c => C c⁻¹ * (J d c - J d 0)) (X*sqSub (K d)) ∧
    Converges (𝓝[≠] (0 : ℝ)) d.L (fun c => C c⁻¹ * (W d c - W d 0)) (dotW d)

def NodeRule : Prop :=
  ∀ d : Size, d.valid → d.moving →
    (E d).Monic ∧ (E d).natDegree = ell d ∧ (Q d).natDegree = ell d-lam d ∧
    (∃ w, nodes d w) ∧ (weightP d).eval (starNode d) = 0 ∧
    ∀ w, nodes d w →
      (∀ i, let z := w i
            z < 0 ∧ (derivative (E d)).eval z ≠ 0 ∧ 0 < pVal d z ∧
            0 < (weightP d).eval z ∧ (weightP d).eval z * (K d).eval z = κ d * (Q d).eval z ∧
            (if d.e = 1 then -4 < z ∧ pVal d z = (z+4)/((d.L:ℝ)+1)
             else z < -1/4 ∧ pVal d z = z*(1+4*z)/d.L)) ∧
      ∀ T : RPoly, T.natDegree ≤ ell d-1 →
        momentAt d w (Q d*T) = T.coeff (ell d-1)

/-- The inner sequence depends on the particular q. The real γ is fixed
through both the frame limit and the subsequent approach to reflection. -/
def bad (d : Size) (γ : ℝ) : Prop :=
  ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 (-1)) ∧
    ∀ i, validQ (q i) ∧
      simultaneous (layout d) (q i) (J d (center γ (q i))) (W d (center γ (q i)))

def DisplacementBound : Prop :=
  ∀ d : Size, d.valid → d.moving →
    ∃ B : ℝ, 0 < B ∧ ∀ γ : ℝ, bad d γ → |γ| ≤ B

end CriticalFeedback.Dilation.Move
