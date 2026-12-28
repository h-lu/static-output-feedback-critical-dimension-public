module

public import Support.FourLimits

/-! The extra moment in the moving-root case, (6.13)–(6.16). -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Four

def along (f : RPoly) (E : Fin 3 → ℝ) : Row := fun j => f * C (E j)

def component (P : Row) (e : Fin 3 → ℝ) : RPoly := dot P (C ∘ e)

def alternant (f g : RPoly) : RPoly := f * derivative g - g * derivative f

def direction (a : ℕ) (R : Rows) (L : Row) (e h E : Fin 3 → ℝ) (ℓ : RPoly) : Prop :=
  let f := component (R 0) e
  let g := component (R 0) h
  let W := alternant f g
  dot e e = 1 ∧ dot h h = 1 ∧ dot e h = 0 ∧ E = cross e h ∧
  IsCoprime f g ∧ max f.natDegree g.natDegree = a ∧
  (∀ i : Fin 4, i ≠ 0 → ∃ b : RPoly, R i = along b E) ∧
  L = along ℓ E ∧ W ≠ 0 ∧ StrictSign (fun u => ℓ.eval u / W.eval u)

def RemainingDirection : Prop :=
  ∀ (a p : ℕ) (Y : Frame3 p) (R : Rows) (L v : Row) (θ : ℝ → ℝ),
    second a p → Frame Y → presentation a p Y R → Profile R L v θ →
    rowBound (2*a-1) v → orthogonalRow (2*a-4) L →
    ∃ (e h E : Fin 3 → ℝ) (ℓ : RPoly), direction a R L e h E ℓ

def movingScale {p : ℕ} (w : Family p) (n : ℕ) : ℝ := w.s n * w.largeScale n

def MovingProjection : Prop :=
  ∀ (a p : ℕ) (w : Family p) (R : Rows) (k : ℕ) (L : Row) (e h E : Fin 3 → ℝ)
    (ℓ : RPoly), second a p → w.Normal a → w.limits a R → w.Dominant →
    polyRowLimit k (w.normalized w.largeScale) L → direction a R L e h E ℓ →
    Asymptotics.IsLittleO atTop
      (fun n => |w.c n| * (w.ε n * w.q n + w.s n^3)) w.largeScale →
    Tendsto (fun n => |w.c n| * w.s n / w.largeScale n) atTop (𝓝 0) ∧
    ∃ B D : RPoly, B.natDegree ≤ a-1 ∧ D.natDegree ≤ a-1 ∧
      polyRowLimit (a-1) (fun n => (fun j =>
        C (w.c n / w.largeScale n) * w.R n 2 j)) (along B E) ∧
      polyRowLimit (a-1) (fun n => (fun j =>
        C (w.c n / w.largeScale n) * w.R n 3 j)) (along D E) ∧
      ℓ = S (3*a-2)*B + S (3*a-3)*D ∧
      let W := alternant (component (R 0) e) (component (R 0) h)
      moment (S (3*a-3)*D*W) = moment (ℓ*W) ∧ moment (ℓ*W) ≠ 0 ∧
      Tendsto (fun n => w.c n * moment (dot (w.L n) (movingTest (w.R n))) /
        movingScale w n) atTop (𝓝 (-3*p*moment (ℓ*W)))

/-- The other evaluation of the same quantity under the determinant identity. -/
def MovingCancellation : Prop :=
  ∀ (a p : ℕ) (w : Family p), second a p → w.BadSequence a → w.Dominant →
    Tendsto (fun n => |w.c n| * w.s n / w.largeScale n) atTop (𝓝 0) →
    Tendsto (fun n => w.c n * moment (dot (w.L n) (movingTest (w.R n))) /
      movingScale w n) atTop (𝓝 0)

end CriticalFeedback.Four
