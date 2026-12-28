module

public import Support.Endpoints

/-! # Shift symbols (12.9) and (15.3) before contraction by any form -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation.Move

/-- Work over the polynomial ring in v. The derivative rows are in w = v². -/
def below {n : ℕ} (Y : Vec n) (k : ℕ) : Submodule RPoly (Vec n) :=
  Submodule.span RPoly {Z | ∃ j : ℕ, j < k ∧ Z = sqV (deriv Y j)}

def moduloLower {n : ℕ} (k : ℕ) (L : Submodule RPoly (Vec n))
    (Y : ℕ → Vec n) (Z : Vec n) : Prop :=
  ∃ W : Vec n, vlim k Y W ∧ W - Z ∈ L

def inputs (s : Lists) (q : ℕ → ℝ) (x : ℕ → Sample s) (v : Values s) : Prop :=
  Tendsto q atTop (𝓝 (-1)) ∧
  (∀ i, validQ (q i) ∧ gradeV s.dF (x i).rows.F ∧ gradeV s.dG (x i).rows.G) ∧
  rowsLimit s (fun i => rowTable s (q i) (x i)) v.rows

def halfPower {n : ℕ} (k : ℕ) (T : Vec n) :=
  scaleV (C (1/2 : ℝ)*X^k) T

def topG (s : Lists) :=
  if s.g%2 = 0 then ψ (nC s) else (X-1)*ψ (nC s)

def EndpointSymbols : Prop :=
  ∀ (s : Lists) (q : ℕ → ℝ) (x : ℕ → Sample s) (v : Values s),
    s.valid → inputs s q x v →
    let L := below v.rows.A (nA s) ⊔ below v.rows.B (nB s)
    let L' := below v.rows.C (nC s) ⊔ below v.rows.D (nD s)
    let F := fun p i => action (q i) p (x i).rows.F
    let A := sqV v.Astar
    let B := sqV v.Bstar
    (Even s.f →
      moduloLower s.dF L (F (ψ (nA s))) (scaleV (X^s.f) A) ∧
      moduloLower s.dF L (F ((X-1)^2 * ψ (nA s-1))) (scaleV (X^(s.f-1)) B)) ∧
    (Odd s.f →
      moduloLower s.dF L (F (ψ (nA s))) (halfPower (s.f-1) (B - scaleV X A)) ∧
      moduloLower s.dF L (F (X * ψ (nA s))) (halfPower (s.f-1) (B + scaleV X A))) ∧
    moduloLower s.dG L' (fun i => action (q i) (topG s) (x i).rows.G)
      (scaleV (X^s.g) (sqV v.Cstar + scaleV X (sqV v.Dstar)))

def priorG (s : Lists) :=
  if s.g%2 = 0 then X * ψ (nC s-1) else X*(X-1) * ψ (nC s-1)

def ShiftTable : Prop :=
  ∀ (s : Lists) (q : ℕ → ℝ) (x : ℕ → Sample s) (v : Values s),
    s.valid → inputs s q x v →
    let L := below v.rows.A (nA s) ⊔ below v.rows.B (nB s)
    let L' := below v.rows.C (nC s-1) ⊔ below v.rows.D (nD s-1)
    let G := fun p i => action (q i) (C (δ (q i))*p) (x i).rows.G
    moduloLower s.dF L (fun i => action (q i) (plus s.f) (x i).rows.F)
      (halfPower (s.f-1) (sqV v.Bstar + scaleV X (sqV v.Astar))) ∧
    (2 ≤ s.g → moduloLower s.dG L' (G (priorG s))
      (scaleV (C (sign s.g)) (halfPower (s.g-2) (sqV v.Cprev - scaleV X (sqV v.Dprev))))) ∧
    moduloLower s.dG L' (G (plus s.g)) (scaleV (X^(s.g-1)) (sqV v.Dprev)) ∧
    (s.g = 1 → vlim s.dG (G X) (sqV v.rows.D))

end CriticalFeedback.Dilation.Move
