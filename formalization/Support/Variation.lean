module

public import Support.Adjacent

/-! # Polynomial separation, reflection and the derivative test, §9 -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation

def UniformSeparation : Prop :=
  ∀ (J W : RPoly) (a b : ℕ), J ≠ 0 → W ≠ 0 → IsCoprime J W →
    a < W.natDegree ∨ b < J.natDegree →
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ j w D H : RPoly, coeffNorm (j-J) < r → coeffNorm (w-W) < r →
        grade a D → grade b H →
        coeffNorm D + coeffNorm H ≤ c * coeffNorm (j*D+w*H)

def WedgeVariation : Prop :=
  ∀ (n h : ℕ) (q : ℕ → ℝ) (U : ℕ → Vec n) (Z : Vec n),
    (∀ i, validQ (q i)) → Tendsto q atTop (𝓝 (-1)) → vlim h U Z →
    let R := part 0 Z
    let S := part 1 Z
    mlim (2*h) (fun i => divided (q i) (U i)) (scaleM (C (-2)) (sqM (wedge R S))) ∧
    mlim h (fun i => scaleM (C (δ (q i))⁻¹) (mpart 1 (divided (q i) (U i))))
      (variation R S)

def kills {n : ℕ} (R S Y : Vec n) (j : ℕ) : Prop :=
  ∀ i < j, applyV R (deriv Y i) = 0 ∧ applyV S (deriv Y i) = 0

def DerivativeSquare : Prop :=
  ∀ (n : ℕ) (R S Y : Vec n), applyV R Y = 0 → applyV S Y = 0 →
    test (variation R S) Y (deriv Y 1) =
      applyV R (deriv Y 1)^2 - X * applyV S (deriv Y 1)^2

def FactorialSaving : Prop :=
  ∀ (n h₀ d j : ℕ) (T Y : Vec n), gradeV h₀ T → gradeV d Y →
    (∀ i < j, applyV T (deriv Y i) = 0) →
      grade ((h₀:ℤ) + d - 2*j) (applyV T (deriv Y j))

def CoefficientTest : Prop :=
  ∀ (n : ℕ) (U Y : Vec n), isometry U →
    (∀ j, kills (part 0 U) (part 1 U) Y j) → Y = 0

def WeightedSquare : Prop :=
  ∀ (l : ℕ) (w a : Fin l → ℝ) (f g : RPoly),
    Function.Injective w → (∀ j, w j < 0 ∧ 0 < a j) →
    grade ((l:ℤ)-1) f → grade ((l:ℤ)-1) g →
    (∑ j, a j * ((f.eval (w j))^2 - w j * (g.eval (w j))^2)) = 0 →
      f = 0 ∧ g = 0

end CriticalFeedback.Dilation
