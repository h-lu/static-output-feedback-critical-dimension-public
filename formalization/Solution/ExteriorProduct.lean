module

public import Solution.AugmentGrade

/-! # Bilinear pairing of the two polynomial exterior vectors -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
open Degree Bridge
variable {F : Type} [Field F] {n m : ℕ}

theorem cauchy_field (A : Mat F n m) (B : Mat F m n) :
    (A*B).det = ∑ I : Pivot n m, (A.submatrix id I.val).det * plucker B I := by
  choose b hb using (ordered_as_form (F := F) (N := m) (m := n))
  let P := fun I : Pivot n m => ∑ r : Fin n → Fin m, (∏ i, A i (r i)) * b r I
  have h (Z : Mat F m n) : (A*Z).det = ∑ I, P I * plucker Z I := by
    simp only [det_mul_expand_rows,hb,P,mul_sum,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  have hc (I : Pivot n m) : (A.submatrix id I.val).det = P I := by
    have he : A * selection F I.val = A.submatrix id I.val := by
      rw [selection,← submatrix_id_id A,← submatrix_mul _ _ id id I.val
        Function.bijective_id,Matrix.mul_one,submatrix_id_id]
    simpa [plucker_selection,he] using h (selection F I.val)
  simp_rw [hc]
  exact h B

theorem ExtGrade.pair {k l : ℤ} {x y : RF} {A : Mat RF n m} {B : Mat RF m n}
    (h : ExtGrade k x Aᵀ) (g : ExtGrade l y B) :
    RGrade (k+l) (x * y * (A*B).det) := by
  rw [cauchy_field,Finset.mul_sum]
  apply RGrade.sum
  intro I _
  rw [mul_mul_mul_comm]
  have ht := h I.val
  rw [← transpose_submatrix,det_transpose] at ht
  exact ht.mul (g I.val)

theorem ExtGrade.exists_rep {k : ℕ} {a : RPoly} {Y : Mat RF m n}
    (h : ExtGrade k (embed a) Y) (ha : a ≠ 0) (hy : Frame Y) :
    ∃ w : Blade m n, represents w a Y ∧ 0 < mass w ∧ ∀ I, (w I).natDegree ≤ k := by
  choose w hw he using fun I => RGrade.iff.mp (h I)
  obtain ⟨r,hr⟩ := hy.minor_ne_zero
  exact ⟨w,he,mass_pos (r := r) (embed_ne_zero.mp ((he r).trans_ne
    (mul_ne_zero (embed_ne_zero.mpr ha) hr))),hw⟩

end CriticalFeedback.Dilation
