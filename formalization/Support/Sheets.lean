module

public import Support.Four
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The four sheets, signs of the cofactors and the two variations. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Four

def root (u : ℝ) (i : Fin 4) : ℂ :=
  let t : ℂ := (Real.sqrt (2+u) : ℂ) / 2 + Complex.I * (Real.sqrt (2-u) : ℂ) / 2
  ![t, t⁻¹, -t, -t⁻¹] i

def Du (u : ℝ) : CPoly := X^4 - C (u : ℂ) * X^2 + 1

def Δ (u : ℝ) : ℂ :=
  ∏ i : Fin 4, ∏ j : Fin 4, if i < j then root u j - root u i else 1

def evalC (f : RPoly) (z : ℂ) : ℂ := f.eval₂ Complex.ofRealHom z

def values {p : ℕ} (Y : Frame3 p) (u : ℝ) : Mat ℂ 4 3 :=
  Matrix.of fun i k => evalC (column Y k) (root u i)

def signed {p : ℕ} (u : ℝ) (j : Fin 4) (f : RPoly) : ℂ :=
  -Δ u * (root u j)⁻¹^(2*p) * evalC f (root u j) /
    (derivative (Du u)).eval (root u j)

def cofactor {p : ℕ} (Y : Frame3 p) (ε u : ℝ) (j : Fin 4) : ℂ :=
  signed (p := p) u j (complementaryDet Y (K p ε))

def variation {p : ℕ} (Y : Frame3 p) (r : ℕ) (u : ℝ) (j : Fin 4) : ℂ :=
  signed (p := p) u j ((determinants Y).coeff r)

def omitDet (j : Fin 4) (A : Mat ℂ 4 3) : ℂ := (A.submatrix j.succAbove id).det

def Sheets : Prop :=
  (∀ u, inside u →
    (∀ i, (Du u).eval (root u i) = 0 ∧ ‖root u i‖ = 1) ∧
    Function.Injective (root u) ∧ root u 1 = star (root u 0) ∧
    root u 3 = star (root u 2) ∧ Δ u ≠ 0 ∧ (Δ u).im = 0 ∧
    ∀ (r : ℕ) (b : RPoly), Complex.ofReal ((trace r b).eval u) =
      ∑ j, (root u j)⁻¹^r * evalC b (root u j) / (derivative (Du u)).eval (root u j)) ∧
  (∀ u v, inside u → inside v → 0 < (Δ u).re * (Δ v).re)

def Cofactors : Prop :=
  ∀ p : ℕ, 0 < p → ∀ (Y : Frame3 p) (u : ℝ), inside u →
    (∀ j : Fin 4, cofactor Y 0 u j = (-1 : ℂ)^j.val * omitDet j (values Y u)) ∧
    (∀ i k, Complex.ofReal ((term Y i k).eval u) =
      (∑ j, values Y u j k * variation Y i u j) / Δ u) ∧
    (∀ ε k, Complex.ofReal ((traceSum Y ε k).eval u) =
      (∑ j, values Y u j k * cofactor Y ε u j) / Δ u)

def alpha (u : ℝ) (j i : Fin 4) : ℝ :=
  if j = i then 0 else if j.val / 2 = i.val / 2 then -(2-u)^2
  else if j.val % 2 = i.val % 2 then -4*(2-u) else 4-u^2

def beta (u : ℝ) (j i : Fin 4) : ℝ :=
  if j ≠ i ∧ j.val / 2 = i.val / 2 then 16*(4-u^2) else 0

def evaluatedK (p : ℕ) (ε u : ℝ) (j : Fin 4) : Mat ℂ (3+p) p :=
  (K p ε).map (fun f => evalC f (root u j))

/-- For each omitted sheet the same three varying linear forms and
analytic factor work on every coefficient frame. Derivatives are in u. -/
def QuotientRows : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ u, inside u → ∀ j : Fin 4,
    ∃ (L : ℝ → Mat ℂ 4 (3+p)) (a : ℝ → ℂ) (d : Fin 4 → ℂ),
      AnalyticAt ℝ a 0 ∧ a 0 = 1 ∧
      (∀ i k, AnalyticAt ℝ (fun ε => L ε i k) 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), L ε * evaluatedK p ε u j = 0 ∧
        ∀ Y : Frame3 p, cofactor Y ε u j =
          (-1 : ℂ)^j.val * a ε * omitDet j (L ε * Y.map Complex.ofReal)) ∧
      ∀ i : Fin 4, i ≠ j → ∀ (Y : Frame3 p) (k : Fin 3),
        let F := fun v => values Y v i k
        let A : ℂ := alpha u j i
        let B : ℂ := beta u j i
        Asymptotics.IsBigO (𝓝 (0 : ℝ))
          (fun ε : ℝ => (L ε * Y.map Complex.ofReal) i k -
            (F u + ε * A * deriv F u +
            (ε : ℂ)^2 * ((A^2/2+B) * deriv (deriv F) u + d i * deriv F u)))
          (fun ε : ℝ => ε^3)

def pairs (a : Fin 4 → ℂ) : Prop := a 1 = star (a 0) ∧ a 3 = star (a 2)

def biv (l m : Fin 4 → ℂ) (i j : Fin 4) : ℂ := l i * m j - l j * m i

def theta (u : ℝ) (l m : Fin 4 → ℂ) : ℝ :=
  let A := -(2-u)^2
  let B := -4*(2-u)
  let D := 4-u^2
  2*(A-B)*‖biv l m 0 2‖^2 + 2*(D-A)*‖biv l m 0 3‖^2

def sheetColumn (l : RF) (u : ℝ) (i : Fin 4) : ℂ :=
  RatFunc.eval Complex.ofRealHom (root u i) l

def rationalRow (A : Fin 3 → RF) (u : ℝ) : Fin 3 → ℝ :=
  fun j => RatFunc.eval (RingHom.id ℝ) u (A j)

def RankTwoSign : Prop :=
  (∀ l m : RF,
    (∃ i j, ¬ OnSheets (fun u => biv (sheetColumn l u) (sheetColumn m u) i j = 0)) →
    OnSheets (fun u => 0 < theta u (sheetColumn l u) (sheetColumn m u))) ∧
  ∀ p : ℕ, 0 < p → ∀ (Y : Frame3 p) (l m : RF) (A B : Fin 3 → RF),
    OnSheets (fun u => ∀ i k, values Y u i k =
      sheetColumn l u i * rationalRow A u k + sheetColumn m u i * rationalRow B u k) →
    let v := fun u => cross (rationalRow A u) (rationalRow B u)
    OnSheets (fun u => ∀ k,
      (∑ i, values Y u i k * variation Y 1 u i) =
        ((theta u (sheetColumn l u) (sheetColumn m u) *
          cross (v u) (fun r => deriv (fun x => v x r) u) k : ℝ) : ℂ))

def quadratic (u : ℝ) (a : Fin 4 → ℂ) : ℂ :=
  ∑ j : Fin 4, (-1 : ℂ)^j.val * omitDet j (Matrix.of fun i k =>
    let L := a i + alpha u j i
    ![1, L, L^2/2 + beta u j i] k)

def RankOneSign : Prop :=
  ∀ u : ℝ, inside u → ∀ a : Fin 4 → ℂ, pairs a →
    let x := (a 0 + a 1 - a 2 - a 3) / 4
    let y := (a 0 - a 1 + a 2 - a 3) / 4
    let z := (a 0 - a 1 - a 2 + a 3) / 4
    let A : ℂ := -((2 - (u : ℂ))^2)
    let B : ℂ := -4*(2 - (u : ℂ))
    let D : ℂ := 4-(u : ℂ)^2
    quadratic u a = 8*((D-B)*x^2 + (A-D)*y^2 + (B-A)*z^2) +
      4*(D-B)*(16*D - (A-B)*(D-A)/2) ∧
    (quadratic u a).im = 0 ∧ 0 < (quadratic u a).re

end CriticalFeedback.Four
