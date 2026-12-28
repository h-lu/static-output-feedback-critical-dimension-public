module

public import Solution.Witness

/-!
Homogeneous coordinates for testing the existence of exceptional frames.
Each ordered minor supplies a matrix of row replacements. On the actual
minor vector it is the frame times an adjugate, even for singular pivots.
Conversely, every nonzero coordinate gives a full rank test matrix.
-/

public section
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback.Degree

variable {m p N : ℕ} {R : Type}

abbrev Orders (m N : ℕ) := Fin m ↪ Fin N

@[expose] def cofactorFrame [Zero R] (x : Orders m N → R) (r : Orders m N) : Mat R N m :=
  Matrix.of fun i j => if h : Function.Injective (Function.update r j i) then
    x ⟨_,h⟩ else 0

theorem cofactor_minor (x : Orders m N → ℂ) (r : Orders m N) :
    (cofactorFrame x r).submatrix r id = x r • (1 : Mat ℂ m m) := by
  ext i j
  simp only [Matrix.submatrix_apply, cofactorFrame, Matrix.of_apply, id,
    Matrix.smul_apply, Matrix.one_apply]
  by_cases hi : i = j
  · subst i
    simp [Function.update_eq_self, r.injective]
  have hr : ¬Function.Injective (Function.update r j (r i)) := by
    intro he
    exact hi (he (by simp [hi]))
  simp [hi, hr]

@[expose] def orderedMinors (Y : Mat ℂ N m) (r : Orders m N) := (Y.submatrix r id).det

theorem cofactor_actual (Y : Mat ℂ N m) (r : Orders m N) :
    cofactorFrame (orderedMinors Y) r = Y * (Y.submatrix r id).adjugate := by
  ext i j
  have hu : Y.submatrix (Function.update r j i) id =
      (Y.submatrix r id).updateRow j (Y i) := by
    ext k l
    simp only [submatrix_apply, updateRow_apply, id]
    by_cases h : k = j <;> simp [h]
  change _ = (Y i ᵥ* (Y.submatrix r id).adjugate) j
  rw [← mulVec_transpose, adjugate_transpose, ← cramer_eq_adjugate_mulVec,
    cramer_transpose_apply, ← hu]
  simp only [cofactorFrame, of_apply]
  split
  · rfl
  · exact (det_submatrix_repeated _ ‹_›).symm

theorem cofactor_cone (S : PlantOver ℂ m p) (x : Orders m (m+p) → ℂ)
    (h : ∀ r, extended S (cofactorFrame x r) = 0) (t : ℂ) :
    ∀ r, extended S (cofactorFrame (t • x) r) = 0 := by
  intro r
  have he : cofactorFrame (t • x) r = cofactorFrame x r * (t • (1 : Mat ℂ m m)) := by
    rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp only [cofactorFrame, Matrix.smul_apply, of_apply]
    split <;> simp
  rw [he, extended_mul, h, mul_zero]

theorem exceptional_iff_cofactors (S : PlantOver ℂ m p) :
    S ∈ exceptional m p ↔ ∃ x : Orders m (m+p) → ℂ, x ≠ 0 ∧
      ∀ r, extended S (cofactorFrame x r) = 0 := by
  constructor
  · rintro ⟨Y,hY,he⟩
    obtain ⟨r,hr⟩ := hY.minor_ne_zero
    have hi : Function.Injective r := by
      by_contra hn
      exact hr (det_submatrix_repeated _ hn)
    refine ⟨orderedMinors Y, fun h => hr (congrFun h ⟨r,hi⟩), fun r => ?_⟩
    rw [cofactor_actual, extended_mul, he, mul_zero]
  · rintro ⟨x,hx,he⟩
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
    refine ⟨cofactorFrame x r, frame_of_submatrix (r := r) ?_, he r⟩
    rw [cofactor_minor, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hr

end CriticalFeedback.Degree
