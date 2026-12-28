module

public import Solution.VaryingTwist

/-! # Finite matrix operations on converging rational functions -/

public section
noncomputable section
open Matrix Filter
namespace CriticalFeedback.Dilation
open Bridge

@[expose] def MatLim {m n : ℕ} (X : ℕ → Mat RF m n) (A : Mat RF m n) : Prop :=
  ∀ i j, FracLim atTop (fun a => X a i j) (A i j)

namespace MatLim
variable {m n s k : ℕ} {X Y : ℕ → Mat RF m n} {A B : Mat RF m n}

theorem const (A : Mat RF m n) : MatLim (fun _ => A) A :=
  fun _ _ => FracLim.const _ _

theorem add (h : MatLim X A) (g : MatLim Y B) :
    MatLim (fun i => X i + Y i) (A+B) := fun _ _ => (h _ _).add (g _ _)

theorem sub (h : MatLim X A) (g : MatLim Y B) :
    MatLim (fun i => X i - Y i) (A-B) := fun _ _ => (h _ _).sub (g _ _)

theorem neg (h : MatLim X A) : MatLim (fun i => -X i) (-A) := fun _ _ => (h _ _).neg

theorem smul {u : ℕ → RF} {a : RF} (h : MatLim X A) (g : FracLim atTop u a) :
    MatLim (fun i => u i • X i) (a • A) := fun _ _ => g.mul (h _ _)

theorem mul {Y : ℕ → Mat RF n k} {B : Mat RF n k} (h : MatLim X A) (g : MatLim Y B) :
    MatLim (fun i => X i * Y i) (A*B) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact FracLim.sum fun _ _ => (h _ _).mul (g _ _)

theorem submat (h : MatLim X A) (I : Fin s → Fin m) (J : Fin k → Fin n) :
    MatLim (fun i => (X i).submatrix I J) (A.submatrix I J) := fun i j => h (I i) (J j)

theorem rows {Y : ℕ → Mat RF k n} {B : Mat RF k n} (h : MatLim X A) (g : MatLim Y B) :
    MatLim (fun i => stack (X i) (Y i)) (stack A B) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => simpa only [finSumFinEquiv_apply_left,stack_top] using h i j
  | inr i => simpa only [finSumFinEquiv_apply_right,stack_bottom] using g i j

theorem cols {Y : ℕ → Mat RF m k} {B : Mat RF m k} (h : MatLim X A) (g : MatLim Y B) :
    MatLim (fun i => beside (X i) (Y i)) (beside A B) := by
  intro i j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j => simpa only [finSumFinEquiv_apply_left,beside_left] using h i j
  | inr j => simpa only [finSumFinEquiv_apply_right,beside_right] using g i j

theorem det {A : Mat RF m m} {X : ℕ → Mat RF m m} (h : MatLim X A) :
    FracLim atTop (fun i => (X i).det) A.det := FracLim.det h

theorem eq (h : MatLim X A) (g : MatLim Y B) (he : X =ᶠ[atTop] Y) : A = B :=
  Matrix.ext fun i j => (h i j).eq (g i j)
    (he.mono fun _ e => congrFun (congrFun e i) j)

variable {U : ℕ → TwinFrame s} {V : TwinFrame s}

theorem top (h : MatLim U V) : MatLim (fun i => upper (U i)) (upper V) :=
  h.submat (Fin.castAdd s) id

theorem bot (h : MatLim U V) : MatLim (fun i => lower (U i)) (lower V) :=
  h.submat (Fin.natAdd s) id

theorem adjusted (h : MatLim U V) : MatLim (fun i => adjust (U i)) (adjust V) :=
  h.top.rows ((const _).mul (h.bot.sub (((const _).mul h.top).smul (FracLim.const _ _))))

theorem unadjusted {u : ℕ → RF} {a : RF} (h : MatLim U V) (g : FracLim atTop u a) :
    MatLim (fun i => unadjust (u i) (U i)) (unadjust a V) :=
  h.top.rows (((const _).mul h.bot).add (((const _).mul h.top).smul g))

theorem mixed (h : MatLim U V) : MatLim (fun i => mixedShift (U i)) (mixedShift V) :=
  ((const _).mul h.top).rows ((const _).mul h.bot)

end MatLim

end CriticalFeedback.Dilation
