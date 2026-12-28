module

public import Support.Transfer

/-!
# Polynomial matrices with graded columns

These lemmas allow column grades to stay fixed when some leading coefficients
vanish. In particular reflection at the sum of the grades never uses a
rank assumption on the matrix of leading coefficients.
-/
public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
section Graded
variable {R ι : Type} [CommRing R]

theorem graded_prod (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
  (natDegree_prod_le s f).trans (Finset.sum_le_sum fun i _ => h i)

theorem coeff_graded_prod (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a) (graded_prod s f d h), ih]

theorem reflect_graded_prod (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    reflect (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, reflect (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      reflect_mul _ _ (h a) (graded_prod s f d h), ih]

theorem reflect_finsetSum (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) :
    reflect d (∑ i ∈ s, f i) = ∑ i ∈ s, reflect d (f i) := by
  ext i
  simp only [coeff_reflect, finsetSum_coeff]

variable [DecidableEq ι] [Fintype ι]

theorem graded_det (A : Matrix ι ι (Polynomial R)) (d : ι → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  rw [det_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun σ _ =>
    (natDegree_smul_le _ _).trans (graded_prod _ (fun i => A (σ i) i) d (fun i => h _ i))

theorem coeff_graded_det (A : Matrix ι ι (Polynomial R)) (d : ι → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.coeff (∑ j, d j) = (Matrix.of fun i j => (A i j).coeff (d j)).det := by
  rw [det_apply, finsetSum_coeff, det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg (fun r : R => Equiv.Perm.sign σ • r)
    (coeff_graded_prod Finset.univ (fun i => A (σ i) i) d (fun i => h _ i))

theorem reflect_graded_det (A : Matrix ι ι (Polynomial R)) (d : ι → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d j) :
    reflect (∑ j, d j) A.det = (Matrix.of fun i j => reflect (d j) (A i j)).det := by
  rw [det_apply, reflect_finsetSum, det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he := reflect_graded_prod Finset.univ (fun i => A (σ i) i) d (fun i => h _ i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul]
    exact he
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, reflect_neg, he]
    rfl

theorem graded_rows_det (A : Matrix ι ι (Polynomial R)) (d : ι → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d i) :
    A.det.natDegree ≤ ∑ i, d i ∧
    A.det.coeff (∑ i, d i) = (Matrix.of fun i j => (A i j).coeff (d i)).det := by
  have ht : ∀ i j, (Aᵀ i j).natDegree ≤ d j := fun i j => h j i
  rw [← det_transpose A, ← det_transpose (Matrix.of _)]
  exact ⟨graded_det _ d ht, coeff_graded_det _ d ht⟩

end Graded

section Continuity
variable {α R : Type} [TopologicalSpace α] [CommRing R] [TopologicalSpace R]


/-- Coefficientwise continuity without choosing a topology on arbitrary polynomials. -/
@[expose] def CoeffContinuous (f : α → Polynomial R) : Prop :=
  ∀ n, Continuous fun x => (f x).coeff n

theorem CoeffContinuous.const (p : Polynomial R) :
    CoeffContinuous (fun _ : α => p) := fun _ => continuous_const

theorem CoeffContinuous.of_C {f : α → R} (hf : Continuous f) :
    CoeffContinuous (fun x => C (f x)) := by
  intro n
  by_cases h : n = 0
  · simpa [h] using hf
  · simp only [coeff_C, ite_eq_right h]
    exact continuous_const

variable [IsTopologicalRing R]

theorem CoeffContinuous.sub {f g : α → Polynomial R}
    (hf : CoeffContinuous f) (hg : CoeffContinuous g) :
    CoeffContinuous (fun x => f x - g x) := by
  intro n
  simp only [coeff_sub]
  exact (hf n).sub (hg n)

theorem CoeffContinuous.add {f g : α → Polynomial R}
    (hf : CoeffContinuous f) (hg : CoeffContinuous g) :
    CoeffContinuous (fun x => f x + g x) := by
  intro n
  simp only [coeff_add]
  exact (hf n).add (hg n)

theorem CoeffContinuous.mul {f g : α → Polynomial R}
    (hf : CoeffContinuous f) (hg : CoeffContinuous g) :
    CoeffContinuous (fun x => f x * g x) := by
  intro n
  simp only [coeff_mul]
  exact continuous_finsetSum _ (fun i _ => (hf i.1).mul (hg i.2))

theorem CoeffContinuous.prod {ι : Type} (s : Finset ι) {f : ι → α → Polynomial R}
    (h : ∀ i, CoeffContinuous (f i)) :
    CoeffContinuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (1 : Polynomial R))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

theorem CoeffContinuous.det {ι : Type} [DecidableEq ι] [Fintype ι]
    {A : α → Matrix ι ι (Polynomial R)} (h : ∀ i j, CoeffContinuous fun x => A x i j) :
    CoeffContinuous (fun x => (A x).det) := by
  intro n
  simp only [det_apply, finsetSum_coeff]
  refine continuous_finsetSum _ fun σ _ => ?_
  have hσ := CoeffContinuous.prod Finset.univ (f := fun i x => A x (σ i) i)
    (fun i => h (σ i) i) n
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simp only [hs, one_smul]
    exact hσ
  · simp only [hs, Units.neg_smul, one_smul, coeff_neg]
    exact hσ.neg

end Continuity
end CriticalFeedback
