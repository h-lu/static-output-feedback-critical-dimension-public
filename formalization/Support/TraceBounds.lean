module

public import Support.Sheets

/-! Section 6. The two polynomial presentations and orthogonal traces. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology

namespace CriticalFeedback.Four

def zRF : RF := embed X
def uRF : RF := zRF ^ 2 + (zRF⁻¹)^2
def pull (f : RPoly) : RF := f.eval₂ (algebraMap ℝ RF) uRF

def encode₁ (a : ℕ) (R : Rows) (k : Fin 3) : RF :=
  zRF^(2*a) * ∑ i : Fin 4, zRF^i.val * pull (R i k)

def encode₂ (a : ℕ) (R : Rows) (k : Fin 3) : RF :=
  zRF^(2*a) * (pull (R 0 k) + (zRF^2 - (zRF⁻¹)^2) * pull (R 1 k) +
    zRF * pull (R 2 k) + zRF⁻¹ * pull (R 3 k))

def grades (a p : ℕ) (i : Fin 4) : ℕ :=
  if p % 4 = 2 then (if i = 0 then a else a-1)
  else if p % 4 = 0 ∧ i = 3 then a-1 else a

def presentation (a p : ℕ) (Y : Frame3 p) (R : Rows) : Prop :=
  (∀ i, rowBound (grades a p i) (R i)) ∧
  ∀ k, embed (column Y k) = if p % 4 = 2 then encode₂ a R k else encode₁ a R k

def parityP {p : ℕ} (Y : Frame3 p) : Row :=
  fun k => if p % 2 = 0 then evenPart (column Y k) else oddPart (column Y k)

def parityQ {p : ℕ} (Y : Frame3 p) : Row :=
  fun k => if p % 2 = 0 then oddPart (column Y k) else evenPart (column Y k)

def cheb₁ (a p : ℕ) (Q : Row) : Row :=
  fun k => ∑ i ∈ Finset.range (2*a + p%2 + 1), C ((Q k).coeff i) * S (2*a-1+i)

def cheb₂ (a : ℕ) (B D : Row) : Row :=
  fun j => S (3*a-2)*B j + S (3*a-3)*D j

def linearTrace (a p : ℕ) (R : Rows) : Row :=
  fun j => -C (3*(p : ℝ)) * (S (3*a-3)*R 0 j + (S (3*a-2)-S (3*a-4))*R 1 j)

def tildeB (p : ℕ) (s : ℝ) (R : Rows) : Row :=
  fun j => R 2 j - C (6*p*s) * R 1 j

def tildeC (p : ℕ) (s : ℝ) (R : Rows) : Row :=
  fun j => R 3 j - C (3*p*s) * (R 0 j - X * R 1 j)

def pairNorm (B D : Row) : ℝ := Real.sqrt (rowNorm B^2 + rowNorm D^2)

def qnorm {p : ℕ} (Y : Frame3 p) (R : Rows) : ℝ :=
  if p % 4 = 2 then pairNorm (R 2) (R 3) else rowNorm (parityQ Y)

def tildeNorm {p : ℕ} (Y : Frame3 p) (s : ℝ) (R : Rows) : ℝ :=
  if p % 4 = 2 then pairNorm (tildeB p s R) (tildeC p s R) else rowNorm (parityQ Y)

def testBound (a p : ℕ) : ℕ := if p % 4 = 2 then 2*a-4 else 2*a-2

def Presentations : Prop :=
  ∀ a p : ℕ, first a p ∨ second a p →
    (∀ Y : Frame3 p, ∃! R : Rows, presentation a p Y R) ∧
    (∀ R : Rows, (∀ i, rowBound (grades a p i) (R i)) →
      ∃! Y : Frame3 p, presentation a p Y R) ∧
    ∀ (Y : Frame3 p) (R : Rows), presentation a p Y R →
      (Frame Y ↔ ∀ v : Fin 3 → ℝ, (∀ i, dot (R i) (C ∘ v) = 0) → v = 0)

def FirstTrace : Prop :=
  ∀ a p : ℕ, first a p →
    (∀ Y : Frame3 p,
      (∀ j, column Y j = X^(p%2) * sqSub (parityP Y j) +
        X^(1-p%2) * sqSub (parityQ Y j)) ∧
      rowBound (2*a+1) (parityP Y) ∧ rowBound (2*a+p%2) (parityQ Y) ∧
      targetTrace Y 0 = cheb₁ a p (parityQ Y) ∧ orthogonalRow (2*a-2) (targetTrace Y 0)) ∧
    ∀ Q : Row, rowBound (2*a+p%2) Q → cheb₁ a p Q = 0 → Q = 0

def SecondTrace : Prop :=
  ∀ a p : ℕ, second a p →
    (∀ B D : Row, rowBound (a-1) B → rowBound a D →
      orthogonalRow (2*a-4) (cheb₂ a B D) ∧ (cheb₂ a B D = 0 → B = 0 ∧ D = 0)) ∧
    ∃ M : ℝ, 0 < M ∧
      ∀ Y ∈ stiefel 3 (3+p), ∀ R, presentation a p Y R →
        targetTrace (p := p) Y 0 = cheb₂ a (R 2) (R 3) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          (fun j => targetTrace (p := p) Y 0 j + C s * linearTrace a p R j) =
            cheb₂ a (tildeB p s R) (tildeC p s R) ∧
          (∀ j, (tildeC p s R j).coeff a =
            -3*p*s*((R 0 j).coeff a - (R 1 j).coeff (a-1))) ∧
          rowNorm (fun j => targetTrace (p := p) Y s j - targetTrace (p := p) Y 0 j -
            C s * linearTrace a p R j) ≤ M * (s^2 * qnorm (p := p) Y R + s^3)

def delta (R : Rows) : ℝ :=
  Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4,
    if i < j then rowNorm (cross (R i) (R j))^2 else 0)

def gamma (R : Rows) : ℝ :=
  Real.sqrt (∑ i : Fin 4,
    coeffNorm (dot (R (i.succAbove 0)) (cross (R (i.succAbove 1)) (R (i.succAbove 2))))^2)

end CriticalFeedback.Four
