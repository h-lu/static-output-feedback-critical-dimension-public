module

public import Solution.ListIndices

/-!
# Expanding determinants by coefficient rows

The coefficient vector on a list can be used at most once. Factoring
out the scalar polynomials leaves a determinant over the reals.
-/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation

variable {ι : Type}

theorem grade.mono {k l : ℤ} {p : RPoly} (h : grade k p) (hle : k ≤ l) : grade l p :=
  h.imp_right (fun hp => hp.trans hle)

theorem grade.mul {k l : ℤ} {p q : RPoly} (h : grade k p) (g : grade l q) :
    grade (k+l) (p*q) := by
  rcases h with rfl|hp
  · exact Or.inl (zero_mul _)
  rcases g with rfl|hq
  · exact Or.inl (mul_zero _)
  right
  have := natDegree_mul_le (p := p) (q := q)
  omega

theorem grade.add {k : ℤ} {p q : RPoly} (h : grade k p) (g : grade k q) :
    grade k (p+q) := by
  rcases h with rfl|hp
  · rwa [zero_add]
  rcases g with rfl|hq
  · exact Or.inr (by rwa [add_zero])
  right
  have := natDegree_add_le p q
  omega

theorem grade.sum {k : ℤ} (s : Finset ι) (f : ι → RPoly)
    (h : ∀ i ∈ s, grade k (f i)) : grade k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (sum_empty)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem grade.prod (s : Finset ι) (k : ι → ℤ) (f : ι → RPoly)
    (h : ∀ i ∈ s, grade (k i) (f i)) : grade (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => right; simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem grade.const (a : ℝ) : grade 0 (C a) := Or.inr (by simp)

variable [Fintype ι] [DecidableEq ι]

theorem rows_sum {S : Type} [CommRing S] {α : ι → Type} [∀ i, Fintype (α i)]
    (v : ∀ i, α i → ι → S) :
    (Matrix.of fun i j => ∑ k, v i k j).det =
      ∑ r : ∀ i, α i, (Matrix.of fun i j => v i (r i) j).det := by
  have h := Matrix.detRowAlternating.toMultilinearMap.map_sum v
  rw [show (fun i => ∑ k, v i k) = (fun i j => ∑ k, v i k j) by
    funext i j;rw [Finset.sum_apply]] at h
  exact h

theorem scalar_expansion (s : ι → Finset ℕ) (w : ι → ℕ → RPoly) (t : ι → ℕ → ι → ℝ) :
    (Matrix.of fun i j => ∑ r ∈ s i, w i r * C (t i r j)).det =
    ∑ u ∈ Fintype.piFinset s, (∏ i, w i (u i)) *
      C ((Matrix.of fun i j => t i (u i) j).det) := by
  let v (i : ι) (r : ℕ) (j : ι) := w i r * C (t i r j)
  have h := Matrix.detRowAlternating.toMultilinearMap.map_sum_finset v s
  rw [show (fun i => ∑ k ∈ s i, v i k) = (fun i j => ∑ k ∈ s i, v i k j) by
    funext i j;rw [Finset.sum_apply]] at h
  refine h.trans (Finset.sum_congr rfl fun u _ => ?_)
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  exact Matrix.det_mul_column (fun i => w i (u i))
    ((Matrix.of fun i j => t i (u i) j).map C)

theorem distinct_indices {s : Finset ι} {u : ι → ℕ} {t : ι → ℕ → ι → ℝ}
    (h : (Matrix.of fun i j => t i (u i) j).det ≠ 0)
    (hs : ∀ i ∈ s, ∀ j ∈ s, t i = t j) : Set.InjOn u s := by
  intro i hi j hj e
  by_contra he
  exact h (Matrix.det_zero_of_row_eq he (funext fun z => by rw [of_apply,of_apply,hs i hi j hj,e]))

theorem expansion_bound (A : Matrix ι ι RPoly) (s : ι → Finset ℕ)
    (w : ι → ℕ → RPoly) (t : ι → ℕ → ι → ℝ) (k : ℤ)
    (h : ∀ i j, A i j = ∑ r ∈ s i, w i r * C (t i r j))
    (hbound : ∀ u : ι → ℕ, (∀ i, u i ∈ s i) →
      (Matrix.of fun i j => t i (u i) j).det ≠ 0 → grade k (∏ i, w i (u i))) :
    grade k A.det := by
  rw [show A = Matrix.of (fun i j => ∑ r ∈ s i, w i r * C (t i r j)) from Matrix.ext h,
    scalar_expansion]
  apply grade.sum
  intro u hu
  by_cases hne : (Matrix.of fun i j => t i (u i) j).det = 0
  · exact Or.inl (by rw [hne,map_zero,mul_zero])
  simpa only [add_zero] using (hbound u (Fintype.mem_piFinset.mp hu) hne).mul
    (grade.const ((Matrix.of fun i j => t i (u i) j).det))

end CriticalFeedback.Dilation

