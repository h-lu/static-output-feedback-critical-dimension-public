module

public import Solution.GraphBasis

/-! # Restricting a determinant to the changed rows of an identity matrix -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation

variable {α β R : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [CommRing R]

theorem det_changed (A : Matrix α α R) {e : β → α} (he : Function.Injective e)
    (h : ∀ i, (¬ ∃ k, e k = i) → ∀ j, A i j = (1 : Matrix α α R) i j) :
    A.det = (A.submatrix e e).det := by
  let P : Matrix α β R := (1 : Matrix α α R).submatrix id e
  let Q : Matrix β α R := (A-1).submatrix e id
  have ha : A = 1 + P * Q := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply,Matrix.mul_apply]
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := hi
      simp [P,Q,Matrix.one_apply,he.eq_iff,ite_mul,add_sub_cancel]
    rw [sum_eq_zero (fun k _ => mul_eq_zero_of_left (by
      simp [P,show i ≠ e k from fun hk => hi ⟨k,hk.symm⟩]) _),add_zero]
    exact h i hi j
  have hb : A.submatrix e e = 1 + Q * P := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply,Matrix.mul_apply]
    simp [P,Q,Matrix.one_apply,he.eq_iff,mul_ite,add_sub_cancel]
  exact (congrArg Matrix.det ha).trans ((det_one_add_mul_comm P Q).trans (congrArg Matrix.det hb).symm)

omit [DecidableEq β] in
theorem sum_changed {S : Type} [AddCommMonoid S] (u v : α → S) {e : β → α}
    (he : Function.Injective e) (h : ∀ i, (¬ ∃ k, e k = i) → u i = v i) :
    (∑ i, u i) + (∑ k, v (e k)) = (∑ i, v i) + (∑ k, u (e k)) := by
  let t := univ.image e
  have hh : ∑ i ∈ tᶜ, u i = ∑ i ∈ tᶜ, v i :=
    sum_congr rfl fun i hi => h i (by simpa [t] using hi)
  rw [← sum_add_sum_compl t u,← sum_add_sum_compl t v,hh]
  simp only [t,sum_image he.injOn]
  ac_rfl

end CriticalFeedback.Dilation
