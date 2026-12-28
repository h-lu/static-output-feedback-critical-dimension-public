module

public import Solution.RationalGrade

/-! # Minor grades under permutations, transposition and dilation -/

public section
noncomputable section
open Finset Matrix
namespace CriticalFeedback.Dilation

variable {n j : ℕ} {A : Mat RF n n} {k : ℤ} {w : RF}

@[expose] def AllMinors (k : ℤ) (w : RF) (A : Mat RF n n) : Prop :=
  ∀ (j : ℕ) (I J : Fin j → Fin n), RGrade k (w * (A.submatrix I J).det)

theorem RGrade.unsort {I J : Fin j → Fin n} (σ τ : Equiv.Perm (Fin j))
    (h : RGrade k (w * (A.submatrix (I ∘ σ) (J ∘ τ)).det)) :
    RGrade k (w * (A.submatrix I J).det) := by
  change RGrade k (w * (((A.submatrix I J).submatrix σ id).submatrix id τ).det) at h
  rw [det_permute',det_permute,mul_left_comm,mul_left_comm w] at h
  exact RGrade.perm σ (RGrade.perm τ h)

theorem RGrade.sort_minor (I J : Fin j → Fin n)
    (h : StrictMono (I ∘ Tuple.sort I) → StrictMono (J ∘ Tuple.sort J) →
      RGrade k (w * (A.submatrix (I ∘ Tuple.sort I) (J ∘ Tuple.sort J)).det)) :
    RGrade k (w * (A.submatrix I J).det) := by
  by_cases hi : Function.Injective I
  · by_cases hj : Function.Injective J
    · exact RGrade.unsort _ _ (h
        ((Tuple.monotone_sort I).strictMono_of_injective (hi.comp (Tuple.sort I).injective))
        ((Tuple.monotone_sort J).strictMono_of_injective (hj.comp (Tuple.sort J).injective)))
    have hz : (A.submatrix I J).det = 0 := by
      rw [← det_transpose,transpose_submatrix]
      exact det_submatrix_repeated (Aᵀ.submatrix id I) hj
    rw [hz,mul_zero];exact RGrade.zero _
  have hz : (A.submatrix I J).det = 0 := det_submatrix_repeated (A.submatrix id J) hi
  rw [hz,mul_zero];exact RGrade.zero _

theorem AllMinors.transpose (h : AllMinors k w A) : AllMinors k w Aᵀ := by
  intro j I J
  rw [← transpose_submatrix,det_transpose]
  exact h j J I

theorem AllMinors.twist {q : ℝ} (h : AllMinors k w A) (hq : q ≠ 0) (c : ℝ) (s : ℕ) :
    AllMinors k (Dilation.twist q c s w) (A.map (Dilation.twist q c s)) := by
  intro j I J
  have ht := (h j I J).twisted_grade hq c s
  rw [map_mul,← det_map_ring] at ht
  rw [twist_eq hq]
  exact ht

theorem AllMinors.diag (h : AllMinors k w A) :
    AllMinors k w (diagSign n * A) := by
  intro j I J
  have he : (diagSign n * A).submatrix I J =
      Matrix.of fun x y => algebraMap ℝ RF (sign (I x).val) * A.submatrix I J x y :=
    by apply Matrix.ext;intro x y;simp [diagSign,diagonal_mul]
  rw [he,det_mul_column,mul_left_comm,← map_prod]
  exact (h j I J).scale _

theorem complement_det (A : Mat RF n n) {e : Fin j → Fin n} (he : Function.Injective e)
    (h : ∀ i, (¬ ∃ s, e s = i) → ∃ k, ∀ y, A i y = (1 : Mat RF n n) k y)
    (hn : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, A i (σ i) ≠ 0) ∧
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : RF) * A.det = (A.submatrix e (σ ∘ e)).det := by
  obtain ⟨σ,hσ⟩ := Degree.nonzero_transversal (show Aᵀ.det ≠ 0 from (det_transpose _).trans_ne hn)
  have ht : ∀ i, A i (σ i) ≠ 0 := hσ
  refine ⟨σ,ht,?_⟩
  rw [← det_permute',det_changed _ he]
  · rfl
  intro i hi y
  obtain ⟨k,hk⟩ := h i hi
  have heq : k = σ i := by
    by_contra h'
    exact ht i ((hk _).trans (Matrix.one_apply_ne h'))
  simp [hk,heq,Matrix.one_apply]

end CriticalFeedback.Dilation
