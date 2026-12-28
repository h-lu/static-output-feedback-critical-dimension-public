module

public import Solution.Kernel
public import Solution.Target

/-!
# Consequences of zero avoidance on the entire Grassmannian

A row of degree below p has at most p coefficient vectors. An m-plane
in their common kernel would annihilate the determinant. At a real or
complex point of rank loss the same argument applies to the positive
coefficients of a constant row combination. Evaluation then kills the
remaining constant coefficient.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {F : Type} [Field F] {m p N n r : ℕ}

theorem coeff_mul_const (W : Mat (Polynomial F) m N) (D : Mat F N r) (i : ℕ) :
    coefficient (W * D.map C) i = coefficient W i * D := by
  ext a b
  simp only [coefficient, Matrix.map_apply, Matrix.mul_apply, finsetSum_coeff, coeff_mul_C]

theorem entriesLE_mul_const {W : Mat (Polynomial F) m N} (h : entriesLE n W)
    (D : Mat F N r) : entriesLE n (W * D.map C) := by
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_mul_C_le _ _).trans (h i k)

theorem entriesLE_det {W : Mat (Polynomial F) m m} (h : entriesLE n W) :
    W.det.natDegree ≤ m*n := by
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_id] using
    graded_det W (fun _ => n) h

theorem coeff_det_of_entriesLE {W : Mat (Polynomial F) m m} (h : entriesLE n W) :
    W.det.coeff (m*n) = (coefficient W n).det := by
  have he := coeff_graded_det W (fun _ => n) h
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_id] at he
  exact he

theorem entriesLE_planeDet {W : Mat (Polynomial F) m N} (h : entriesLE n W) (Y : Mat F N m) :
    (planeDet W Y).natDegree ≤ m*n := entriesLE_det (entriesLE_mul_const h Y)

theorem reflect_planeDet {W : Mat (Polynomial F) m N} (h : entriesLE n W) (Y : Mat F N m) :
    planeDet (W.map (reflect n)) Y = reflect (m*n) (planeDet W Y) := by
  have he := reflect_graded_det _ (fun _ => n) (entriesLE_mul_const h Y)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_id] at he
  rw [planeDet, planeDet, he]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, reflect_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (W i k), reflect_C_mul, mul_comm]

theorem frame_mul_left {D : Mat F N N} (hd : D.det ≠ 0) {Y : Mat F N m} (hy : Frame Y) :
    Frame (D * Y) := (rank_mul_eq_right_of_det_ne_zero D Y hd).trans hy

theorem coeff_vecMul_const (w : Fin N → Polynomial F) (Y : Mat F N m) (j : Fin m) (i : ℕ) :
    ((w ᵥ* (Y.map C)) j).coeff i = ((fun k => (w k).coeff i) ᵥ* Y) j := by
  simp [Matrix.vecMul, dotProduct, coeff_mul_C]

theorem eval_vecMul_const (w : Fin N → Polynomial F) (Y : Mat F N m) (j : Fin m) (z : F) :
    ((w ᵥ* (Y.map C)) j).eval z = ((fun k => (w k).eval z) ᵥ* Y) j := by
  simp [Matrix.vecMul, dotProduct, eval_finsetSum, eval_mul]

theorem baseFree_vec {W : Mat (Polynomial F) m N} (h : BaseFree W)
    {a : Fin m → Polynomial F} (ha : a ≠ 0) {Y : Mat F N m} (hy : Frame Y) :
    (a ᵥ* W) ᵥ* Y.map C ≠ 0 := by
  rw [vecMul_vecMul]
  exact fun he => h Y hy (exists_vecMul_eq_zero_iff.mp ⟨a, ha, he⟩)

theorem baseFree_no_short_row {W : Mat (Polynomial F) m (m+p)} (h : BaseFree W)
    (i : Fin m) : ∃ k, p ≤ (W i k).natDegree := by
  by_contra! hd
  let A : Mat F p (m+p) := .of fun j k => (W i k).coeff j.val
  obtain ⟨Y, hy, he⟩ := frame_of_ker A (m := m) (Nat.add_le_add_left A.rank_le_height m)
  apply h Y hy
  apply det_eq_zero_of_row_eq_zero i
  intro j
  ext t
  rw [coeff_zero, Matrix.mul_apply, finsetSum_coeff]
  by_cases ht : t < p
  · simp only [Matrix.map_apply, coeff_mul_C]
    exact congrArg (fun B => B ⟨t,ht⟩ j) he
  · apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.map_apply, coeff_mul_C, coeff_eq_zero_of_natDegree_lt ((hd k).trans_le
      (le_of_not_gt ht)), zero_mul]

theorem row_combo_eval (W : Mat (Polynomial F) m N) (a : Fin m → F) (z : F) :
    (fun k => (((C ∘ a) ᵥ* W) k).eval z) = a ᵥ* atPoint W z := by
  funext k
  simp [Matrix.vecMul, dotProduct, atPoint, eval_finsetSum, eval_mul]

theorem baseFree_eval_rank {W : Mat (Polynomial F) m (m+p)} (h : BaseFree W)
    (hd : entriesLE p W) (z : F) : (atPoint W z).rank = m := by
  by_contra hn
  obtain ⟨a, ha, he⟩ := rank_deficient_iff.mp hn
  have ha' : C ∘ a ≠ 0 := by
    intro he'
    apply ha
    funext i
    exact C_injective ((congrFun he' i).trans C_0.symm)
  let w := (C ∘ a) ᵥ* W
  have hw (j : Fin (m+p)) : (w j).natDegree ≤ p :=
    natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_C_mul_le _ _).trans (hd k j))
  let A : Mat F p (m+p) := .of fun i j => (w j).coeff (i.val+1)
  obtain ⟨Y, hy, hey⟩ := frame_of_ker A (m := m) (Nat.add_le_add_left A.rank_le_height m)
  apply baseFree_vec h ha' hy
  funext j
  let f := (w ᵥ* Y.map C) j
  have hdeg : f.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [show f = _ from rfl, coeff_vecMul_const]
    by_cases ht : i ≤ p
    · have hz := congrArg (fun B => B ⟨i-1, by omega⟩ j) hey
      change ((fun k => (w k).coeff (i-1+1)) ᵥ* Y) j = 0 at hz
      rwa [Nat.sub_add_cancel hi] at hz
    · have hz : (fun k => (w k).coeff i) = 0 :=
        funext (fun k => coeff_eq_zero_of_natDegree_lt ((hw k).trans_lt (lt_of_not_ge ht)))
      rw [hz, zero_vecMul, Pi.zero_apply]
  have hf : f.eval z = 0 := by
    unfold f w
    rw [eval_vecMul_const, row_combo_eval, he, zero_vecMul, Pi.zero_apply]
  have hc := eq_C_of_natDegree_eq_zero hdeg
  rw [hc, eval_C] at hf
  exact hc.trans (by rw [hf, C_0]; rfl)

theorem Excludes.baseFree {V : Mat RPoly m (m+p)} (h : Excludes V) : BaseFree V := by
  intro Y hy he
  exact h.2 Y hy 0 (by rw [he, C_0, zero_mul])

end CriticalFeedback
