module

public import Solution.Product
public import Solution.SchubertCharts
public import Solution.Saturation

/-!
# The Wronskian and its leading coefficient

Column polynomials in a highest-pivot basis have distinct degrees. After
multiplying derivative row i by X^i, each column has grade its original
degree. The coefficient at that grade is a falling factorial times the
leading coefficient, including when the derivative vanishes. This gives
the exact Vandermonde factor and the degree bound on every frame.
-/

public section
noncomputable section
open Matrix Polynomial Finset
open scoped Classical

namespace CriticalFeedback.Degree
variable {m p N : ℕ} {Y : Mat ℂ N m}

theorem column_coeff (Y : Mat ℂ N m) (j : Fin m) (i : Fin N) :
    (columnPoly Y j).coeff i.val = Y i j := by
  simp [columnPoly, Fin.val_inj]

theorem column_ne (hy : Frame Y) (j : Fin m) : columnPoly Y j ≠ 0 := by
  intro h
  apply (frame_iff_independent.mp hy).ne_zero j
  funext i
  exact (column_coeff Y j i).symm.trans (by rw [h, coeff_zero]; rfl)

theorem column_lt (j : Fin m) (Y : Mat ℂ (m+p) m) :
    (columnPoly Y j).natDegree < m+p := by
  have hn : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hb : (columnPoly Y j).natDegree ≤ m+p-1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

theorem supported_degrees {I : Pivot m N} (h : Supported I Y) (he : Y.submatrix I.val id = 1)
    (j : Fin m) : (columnPoly Y j).natDegree = (I.val j).val := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    by_cases hi : i ≤ I.val j
    · exact (natDegree_C_mul_X_pow_le _ _).trans hi
    · simp [h i j (lt_of_not_ge hi)]
  · rw [column_coeff]
    have hh : Y (I.val j) j = (1 : Mat ℂ m m) j j := congrArg (fun A => A j j) he
    simp [hh]

theorem increasing_basis (hy : Frame Y) :
    ∃ U : Mat ℂ m m, U.det ≠ 0 ∧ IncreasingDegrees (Y * U) := by
  obtain ⟨I,hI,hs,_⟩ := highest_pivot hy
  refine ⟨_, (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hI)).ne_zero, ?_⟩
  change StrictMono (fun j => (columnPoly (normalizedBasis Y I.val) j).natDegree)
  simp_rw [supported_degrees hs (normalizedBasis_rows hI)]
  exact Fin.val_strictMono.comp I.property

theorem sum_indices (m : ℕ) : ∑ i : Fin m, i.val = Nat.choose m 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

theorem degree_sum_le {Y : BasisMat ℂ m p} (h : IncreasingDegrees Y) :
    (∑ j, (columnPoly Y j).natDegree) ≤ m*p + Nat.choose m 2 := by
  let I : Pivot m (m+p) := ⟨fun j => ⟨_,column_lt j Y⟩, fun _ _ hij => h hij⟩
  rw [← sum_indices, ← weight_top m p, weight_add]
  exact sum_le_sum fun j _ => below_top I j

theorem derivative_coeff (f : CPoly) (k d : ℕ) :
    (X^k * derivative^[k] f).coeff d = (d.descFactorial k : ℂ) * f.coeff d := by
  rw [coeff_X_pow_mul']
  by_cases h : k ≤ d
  · rw [ite_eq_left h, coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
  · rw [ite_eq_right h, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h),
      Nat.cast_zero, zero_mul]

theorem derivative_grade (f : CPoly) (k : ℕ) :
    (X^k * derivative^[k] f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [derivative_coeff, coeff_eq_zero_of_natDegree_lt hd, mul_zero]

theorem wronskian_apply (Y : BasisMat ℂ m p) (i j : Fin m) :
    (complexRows (wronskianRows m p) * Y.map C) i j =
      derivative^[i.val] (columnPoly Y j) := by
  rw [columnPoly, iterate_derivative_sum, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  change Polynomial.map Complex.ofRealHom (derivative^[i.val] (X ^ k.val)) * C (Y k j) = _
  rw [← iterate_derivative_map, Polynomial.map_pow, Polynomial.map_X, iterate_derivative_C_mul, mul_comm]

theorem wronskian_grade (Y : BasisMat ℂ m p) :
    let d := fun j => (columnPoly Y j).natDegree
    let a := fun j => (columnPoly Y j).leadingCoeff
    let f := planeDet (complexRows (wronskianRows m p)) Y
    let g := X^(Nat.choose m 2) * f
    g.natDegree ≤ ∑ j, d j ∧
      g.coeff (∑ j, d j) = (∏ j, a j) * (vandermonde (fun j => (d j : ℂ))).det := by
  intro d a f g
  let A := diagonal (fun i : Fin m => (X : CPoly)^i.val) *
    (complexRows (wronskianRows m p) * Y.map C)
  have hg : g = A.det := by
    rw [show A = _ from rfl, Matrix.det_mul, Matrix.det_diagonal, prod_pow_eq_pow_sum, sum_indices]
    rfl
  have hb (i j : Fin m) : (A i j).natDegree ≤ d j := by
    dsimp only [A]
    rw [Matrix.diagonal_mul, wronskian_apply]
    exact derivative_grade _ _
  rw [hg]
  refine ⟨graded_det A d hb, ?_⟩
  let M := Matrix.of fun i j : Fin m => ((d i).descFactorial j.val : ℂ)
  have he : (Matrix.of fun i j => (A i j).coeff (d j)) = Mᵀ * diagonal a := by
    ext i j
    simp only [A, M, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.diagonal_mul, wronskian_apply, derivative_coeff, d, coeff_natDegree, a]
  rw [coeff_graded_det _ _ hb, he, Matrix.det_mul, det_transpose, det_diagonal, mul_comm]
  rw [show M.det = _ from falling_det ℂ d]

theorem wronskian_strict {Y : BasisMat ℂ m p} (hy : Frame Y) (hd : IncreasingDegrees Y) :
    let f := planeDet (complexRows (wronskianRows m p)) Y
    let d := fun j => (columnPoly Y j).natDegree
    f ≠ 0 ∧ f.natDegree + Nat.choose m 2 = ∑ j, d j ∧
      f.leadingCoeff = (∏ j, (columnPoly Y j).leadingCoeff) *
        ∏ i, ∏ j, if i < j then (d j : ℂ) - d i else 1 := by
  intro f d
  let g := X^(Nat.choose m 2) * f
  let v := fun j => (d j : ℂ)
  have hv : Function.Injective v := fun _ _ he => hd.injective (Nat.cast_injective he)
  obtain ⟨hg,he⟩ := wronskian_grade Y
  have hc : g.coeff (∑ j, d j) ≠ 0 := he.trans_ne
    (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => leadingCoeff_ne_zero.mpr (column_ne hy j))
      (det_vandermonde_ne_zero_iff.mpr hv))
  have hn : f ≠ 0 := by intro h; simp [g,h] at hc
  have ht : g.natDegree = ∑ j, d j := natDegree_eq_of_le_of_coeff_ne_zero hg hc
  refine ⟨hn, (natDegree_X_pow_mul _ hn).symm.trans ht, ?_⟩
  have hl : g.leadingCoeff = f.leadingCoeff := by
    dsimp only [g]
    rw [mul_comm, leadingCoeff_mul_X_pow]
  rw [← hl, ← coeff_natDegree, ht, he, det_vandermonde]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  have hh : univ.filter (fun j : Fin m => i < j) = Ioi i := by ext; simp
  rw [hh]

theorem wronskian_base {Y : BasisMat ℂ m p} (hy : Frame Y) :
    planeDet (complexRows (wronskianRows m p)) Y ≠ 0 ∧
      (planeDet (complexRows (wronskianRows m p)) Y).natDegree ≤ m*p := by
  obtain ⟨U,hu,hd⟩ := increasing_basis hy
  obtain ⟨hn,he,_⟩ := wronskian_strict (hy.mul hu) hd
  rw [planeDet_mul] at hn he
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hu)] at he
  exact ⟨right_ne_zero_of_mul hn, Nat.le_of_add_le_add_right (he.le.trans (degree_sum_le hd))⟩

theorem wronskianLeading : WronskianLeading := by
  intro m p _ _ Y hy
  exact ⟨increasing_basis hy, (wronskian_base hy).1, (wronskian_base hy).2,
    fun h => (wronskian_strict hy h).2⟩

end CriticalFeedback.Degree
