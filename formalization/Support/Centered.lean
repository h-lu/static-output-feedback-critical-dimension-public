module

public import Support.Variation

/-! # Comparison with center zero, §10 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Centered

def layout (d : Size) : Lists := ⟨d.a, d.g, d.D, d.dG⟩
def top (d : Size) := d.L-1+d.e
def ell (d : Size) := (d.L-d.e)/2

def CenterLists : Prop :=
  ∀ d : Size, d.valid → d.centered →
    let s := layout d
    s.valid ∧ Odd s.g ∧ s.h = (s.f+s.g)*(d.b+1) ∧
    s.jGrade = top d ∧ s.wGrade = d.L ∧
    ∀ q : ℝ, validQ q → adjacent d q 0 →
      simultaneous s q (P (top d)) (P (d.L-d.e))

def normal (d : Size) (q : ℝ) (x : ℕ → Sample (layout d)) : Prop :=
  tendsTo (layout d) q (P (top d)) (P (d.L-d.e)) x ∧
  ∀ i, isometry (covector (layout d) q (x i)) ∧ normV (x i).rows.G = 1 ∧
    (x i).J.coeff (top d) = 1 ∧ (x i).W.coeff (d.L-d.e) = 1

def CenterNormalization : Prop :=
  ∀ d : Size, d.valid → d.centered → ∀ q, validQ q →
    simultaneous (layout d) q (P (top d)) (P (d.L-d.e)) → ∃ x, normal d q x

def phi2 {n : ℕ} (U G : Vec n) : Polynomial RPoly :=
  ∑ i, C (U i) * (G i).map C

def factors (g : ℕ) (q : ℝ) : Polynomial RPoly :=
  ∏ i ∈ Finset.range g, (X - C (C (q^i)*X))

def μ (s : Lists) (q : ℝ) (x : Sample s) :=
  x.β / ∏ j ∈ Finset.range s.g, (q^s.g - q^j)

def TG (s : Lists) := s.g*s.dG - Nat.choose s.g 2
def ρ (s : Lists) (q : ℝ) (x : Sample s) :=
  sign s.f * q^(TG s) * x.α / q^s.pow
def backward (s : Lists) (q : ℝ) (x : Sample s) :=
  applyV (dil q (covector s q x)) x.rows.F /ₘ X^s.f
def monicBack (s : Lists) (q : ℝ) (x : Sample s) :=
  C (ρ s q x)⁻¹ * backward s q x

def highRow (d : Size) (q : ℝ) (x : Sample (layout d)) :=
  let s := layout d
  X^(d.b-1) * applyV (covector s q x) (constV (vCoeff x.rows.G s.dG))

def FactorAndBack : Prop :=
  ∀ d : Size, d.valid → d.centered → ∀ (q : ℝ) (x : ℕ → Sample (layout d)),
    validQ q → normal d q x →
    let s := layout d
    ∀ i, let z := x i
         let U := covector s q z
         (∃ Ξ : Polynomial RPoly,
           phi2 U z.rows.G = factors s.g q * Ξ ∧ Ξ.natDegree ≤ d.b ∧
           (∀ j, grade (s.h-s.g : ℕ) (Ξ.coeff j)) ∧
           Ξ.eval (C (q^s.g)*X) = C (μ s q z) * z.W ∧
           grade (d.L-1 : ℕ) (highRow d q z) ∧
           (highRow d q z).coeff (d.L-1) = (Ξ.coeff d.b).coeff (s.h-s.g)) ∧
         X^s.f * backward s q z = applyV (dil q U) z.rows.F ∧
         (backward s q z).coeff (top d) = ρ s q z ∧ ρ s q z ≠ 0 ∧
         grade (top d) (backward s q z)

/-- Lemma 10.2. The first bound may depend on q and on the convergent input.
The second limit is taken on the first limits of the monic polynomials. -/
def BackwardLimits : Prop :=
  ∀ d : Size, d.valid → d.centered →
    let s := layout d
    (∃ r : ℝ, 0 < r ∧ ∀ q, validQ q → |q+1| < r →
      ∀ x, normal d q x →
        (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ i, coeffNorm (monicBack s q (x i)) ≤ C₀) ∧
        ∃ (ψ : ℕ → ℕ) (B : RPoly), StrictMono ψ ∧
          PolyLimit (top d) (fun i => monicBack s q (x (ψ i))) B ∧ B.Monic) ∧
    ∀ (q : ℕ → ℝ) (x : ℕ → ℕ → Sample s) (B : ℕ → RPoly),
      (∀ i, validQ (q i) ∧ normal d (q i) (x i) ∧
        PolyLimit (top d) (fun j => monicBack s (q i) (x i j)) (B i)) →
      Tendsto q atTop (𝓝 (-1)) → PolyLimit (top d) B (P (top d))

def HighComparison : Prop :=
  ∀ d : Size, d.valid → d.centered → ∀ q x, validQ q → normal d q x →
    let s := layout d
    ∀ i, let z := x i
         let V := highRow d q z
         ∃ HJ HW : RPoly, grade (d.L-1 : ℕ) HJ ∧ grade (top d-1 : ℕ) HW ∧
           -(monicBack s q z * V) = z.J*HJ + z.W*HW ∧
           (d.e = 0 → HJ.coeff (top d) = -(V.coeff (d.L-1) / q^s.g) ∧
             μ s q z = q^(s.g*d.b) * V.coeff (d.L-1)) ∧
           (d.e = 1 → HW.coeff (d.L-1) =
             -(μ s q z * q^(Nat.choose s.g 2) / q^(TG s) * (q^s.g-1)))

def First (d : Size) (q : ℝ) (U G : Vec (layout d).n) (a : ℝ) : Prop :=
  let s := layout d
  ∃ x, normal d q x ∧ vlim s.h (fun i => covector s q (x i)) U ∧
    vlim s.dG (fun i => (x i).rows.G) G ∧ Tendsto (fun i => μ s q (x i)) atTop (𝓝 a)

def FirstExtraction : Prop :=
  ∀ d : Size, d.valid → d.centered → ∀ q, validQ q →
    simultaneous (layout d) q (P (top d)) (P (d.L-d.e)) →
      ∃ U G a, First d q U G a

def VanishingEvaluation : Prop :=
  ∀ d : Size, d.valid → d.centered →
    ∀ (q a : ℕ → ℝ) (U G : ℕ → Vec (layout d).n),
      Tendsto q atTop (𝓝 (-1)) → (∀ i, validQ (q i) ∧ First d (q i) (U i) (G i) (a i)) →
      Tendsto a atTop (𝓝 0)

def V₀ (d : Size) := evenPart (reflect (top d) (P (top d)))
def E₀ (d : Size) := evenPart (reflect (d.L-d.e) (P (d.L-d.e)))

def CenterNodes : Prop :=
  ∀ d : Size, d.valid → d.centered →
    sqSub (V₀ d) = reflect (top d) (P (top d)) ∧
    X^d.e * sqSub (E₀ d) = reflect d.L (P (d.L-d.e)) ∧
    IsCoprime (sqSub (V₀ d)) (X^d.e * sqSub (E₀ d)) ∧
    (E₀ d).natDegree = ell d ∧
    ∃ w : Fin (ell d) → ℝ, Function.Injective w ∧ ∀ i, w i < -1/4 ∧
      (E₀ d).eval (w i) = 0 ∧ (derivative (E₀ d)).eval (w i) ≠ 0 ∧
      (V₀ d).eval (w i) / (derivative (E₀ d)).eval (w i) =
        -((w i)^d.e * (1+4*w i)) / ((d.L : ℝ)+1-d.e)

def CenterTest : Prop :=
  ∀ d : Size, d.valid → d.centered →
    let s := layout d
    ∀ (q a : ℕ → ℝ) (U G : ℕ → Vec s.n),
      Tendsto q atTop (𝓝 (-1)) → (∀ i, validQ (q i) ∧ First d (q i) (U i) (G i) (a i)) →
      Tendsto a atTop (𝓝 0) →
      ∃ (ψ : ℕ → ℕ) (Z Y : Vec s.n), StrictMono ψ ∧
        vlim s.h (fun i => reflect s.h ∘ U (ψ i)) Z ∧
        vlim s.dG (fun i => reflect s.dG ∘ G (ψ i)) Y ∧
        isometry Z ∧ normV Y = 1 ∧
        ((X^2-C (X^2) : Polynomial RPoly)^((s.g-1)/2+1) ∣ phi2 Z Y) ∧
        let R := part 0 Z
        let S := part 1 Z
        ∀ π : ℕ, π ≤ 1 →
          kills R S (part π Y) ((s.g-1)/2+1) ∧
          ∀ j : ℕ, (s.g-1)/2 ≤ j →
          ∀ w : Fin (ell d) → ℝ, Function.Injective w → (∀ i, (E₀ d).eval (w i) = 0) →
          let T := deriv (part π Y) j
          (∑ i, (test (variation R S) T (deriv T 1)).eval (w i) /
            ((derivative (E₀ d)).eval (w i) * (V₀ d).eval (w i))) = 0

def CenteredExclusion : Prop :=
  ∀ d : Size, d.valid → d.centered →
    ∃ r : ℝ, 0 < r ∧ ∀ θ : ℝ, validQ θ → |θ+1| < r → ¬ adjacent d θ 0

end CriticalFeedback.Dilation.Centered
