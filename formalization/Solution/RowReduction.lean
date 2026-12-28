module

public import Solution.BaseFree

/-!
# Row reduction with an exact minor bound

We minimize the sum of the row degrees under unimodular transformations.
A dependence among the leading rows can be shifted to the maximal degree
in its support. Replacing the corresponding row then strictly lowers the
sum. A nonvanishing maximal minor of the leading matrix certifies the sum
at a minimum, even if other maximal minors vanish identically.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {m N p : ℕ}

theorem Unimodular.one (m : ℕ) : Unimodular (1 : Mat RPoly m m) :=
  ⟨1, one_ne_zero, by rw [C_1, det_one]⟩

theorem Unimodular.mul {U D : Mat RPoly m m} (hu : Unimodular U) (hd : Unimodular D) :
    Unimodular (U * D) := by
  obtain ⟨a, ha, he⟩ := hu
  obtain ⟨b, hb, he'⟩ := hd
  exact ⟨a*b, mul_ne_zero ha hb, by rw [Matrix.det_mul, he, he', _root_.map_mul]⟩

theorem Unimodular.det_ne {U : Mat RPoly m m} (hu : Unimodular U) : U.det ≠ 0 := by
  obtain ⟨_, ha, he⟩ := hu
  rw [he]
  exact C_ne_zero.mpr ha

theorem Unimodular.baseFree {U : Mat RPoly m m} (hu : Unimodular U)
    {V : Mat RPoly m N} (hv : BaseFree V) : BaseFree (U * V) := by
  intro Y hy
  rw [planeDet, Matrix.mul_assoc, Matrix.det_mul]
  exact mul_ne_zero hu.det_ne (hv Y hy)

theorem Unimodular.minor_degree {U : Mat RPoly m m} (hu : Unimodular U)
    (V : Mat RPoly m N) (I : Fin m → Fin N) :
    (minor (U * V) I).natDegree = (minor V I).natDegree := by
  obtain ⟨c, hc, he⟩ := hu
  rw [minor, submatrix_mul _ _ id id _ Function.bijective_id, submatrix_id_id,
    Matrix.det_mul, he, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)]
  rfl

namespace Rows

@[expose] def degree (V : Mat RPoly m N) (i : Fin m) : ℕ :=
  Finset.univ.sup fun j => (V i j).natDegree

@[expose] def leading (V : Mat RPoly m N) : Mat ℝ m N :=
  .of fun i j => (V i j).coeff (degree V i)

theorem le_degree (V : Mat RPoly m N) (i : Fin m) (j : Fin N) :
    (V i j).natDegree ≤ degree V i := Finset.le_sup (f := fun k => (V i k).natDegree)
      (Finset.mem_univ j)

theorem degree_lower {V : Mat RPoly m (m+p)} (h : BaseFree V) (i : Fin m) :
    p ≤ degree V i := by
  obtain ⟨j, hj⟩ := baseFree_no_short_row h i
  exact hj.trans (le_degree V i j)

theorem lt_of_coeff_zero {d : ℕ} (hd : 0 < d) {f : RPoly}
    (h : f.natDegree ≤ d) (he : f.coeff d = 0) : f.natDegree < d := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa using hd
  exact h.lt_of_ne fun e => leadingCoeff_ne_zero.mpr hf
    (by rw [← coeff_natDegree, e]; exact he)

theorem shifted_degree (d : ℕ) (a : ℝ) (V : Mat RPoly m N) (i : Fin m) (j : Fin N)
    (h : a ≠ 0 → degree V i ≤ d) :
    (C a * X^(d - degree V i) * V i j).natDegree ≤ d ∧
    (C a * X^(d - degree V i) * V i j).coeff d = a * leading V i j := by
  by_cases ha : a = 0
  · simp [ha]
  have hi := h ha
  have he : d - degree V i + degree V i = d := Nat.sub_add_cancel hi
  have hb := natDegree_C_mul_X_pow_le a (d - degree V i)
  refine ⟨natDegree_mul_le.trans ((Nat.add_le_add hb (le_degree V i j)).trans he.le), ?_⟩
  have hc := coeff_mul_add_eq_of_natDegree_le hb (le_degree V i j)
  rw [he, coeff_C_mul, coeff_X_pow_self, mul_one] at hc
  exact hc

theorem decrease {V : Mat RPoly m (m+p)} (hp : 0 < p) (hv : BaseFree V)
    (hr : (leading V).rank ≠ m) :
    ∃ D : Mat RPoly m m, Unimodular D ∧ (∑ i, degree (D * V) i) < ∑ i, degree V i := by
  obtain ⟨a, ha, he⟩ := rank_deficient_iff.mp hr
  let s := Finset.univ.filter fun i => a i ≠ 0
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (degree V) hne
  have hi' : a i ≠ 0 := (Finset.mem_filter.mp hi).2
  let v : Fin m → RPoly := fun k => C (a k) * X^(degree V i - degree V k)
  let D := (1 : Mat RPoly m m).updateRow i v
  have hd : Unimodular D := by
    have ht := Matrix.det_updateRow_sum (1 : Mat RPoly m m) i v
    rw [← Matrix.vecMul_eq_sum, vecMul_one, det_one, smul_eq_mul, mul_one] at ht
    exact ⟨a i, hi', ht.trans (by simp [v])⟩
  have hrow : degree (D * V) i < degree V i := by
    refine (Finset.sup_lt_iff (show (⊥ : ℕ) < degree V i from hp.trans_le
      (degree_lower hv i))).mpr fun j _ => ?_
    change ((Matrix.updateRow 1 i v * V) i j).natDegree < _
    rw [Matrix.updateRow_mul, Matrix.updateRow_self]
    have ht (k : Fin m) := shifted_degree (degree V i) (a k) V k j (fun hk =>
      hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
    apply lt_of_coeff_zero (hp.trans_le (degree_lower hv i))
    · exact natDegree_sum_le_of_forall_le _ _ (fun k _ => (ht k).1)
    · rw [Matrix.vecMul_apply, dotProduct, finsetSum_coeff]
      exact (Finset.sum_congr rfl (fun k _ => (ht k).2)).trans (congrFun he j)
  refine ⟨D, hd, Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, hrow⟩⟩
  intro k _
  by_cases hk : k = i
  · exact hk.symm ▸ hrow.le
  · simp only [degree, D, Matrix.updateRow_mul, Matrix.one_mul, Matrix.updateRow_ne hk]
    exact le_rfl

theorem reduced_exists {V : Mat RPoly m (m+p)} (hp : 0 < p) (hv : BaseFree V) :
    ∃ U : Mat RPoly m m, Unimodular U ∧ (leading (U * V)).rank = m := by
  classical
  let P := fun n => ∃ U : Mat RPoly m m, Unimodular U ∧ (∑ i, degree (U * V) i) = n
  have hex : ∃ n, P n := ⟨_, 1, Unimodular.one _, rfl⟩
  obtain ⟨U, hu, he⟩ := Nat.find_spec hex
  refine ⟨U, hu, ?_⟩
  by_contra hn
  obtain ⟨D, hd, hlt⟩ := decrease hp (hu.baseFree hv) hn
  rw [he, ← Matrix.mul_assoc] at hlt
  exact (Nat.find_min hex hlt) ⟨D * U, hd.mul hu, rfl⟩

theorem sharp_minor {V : Mat RPoly m N} (hr : (leading V).rank = m) :
    ∃ I : Fin m → Fin N, (minor V I).natDegree = ∑ i, degree V i := by
  obtain ⟨I, hi⟩ := exists_minor_of_rank hr
  have h := graded_rows_det (V.submatrix id I) (degree V) (fun i j => le_degree V i (I j))
  exact ⟨I, Nat.le_antisymm h.1 (le_natDegree_of_ne_zero (h.2.trans_ne hi))⟩

theorem balanced {V : Mat RPoly m (m+p)} (hv : BaseFree V)
    (hr : (leading V).rank = m) (hd : minorsLE (m*p) V) :
    entriesLE p V ∧ (coefficient V p).rank = m ∧ ∃ I, (minor V I).natDegree = m*p := by
  obtain ⟨I, hi⟩ := sharp_minor hr
  have hl : ∀ i ∈ Finset.univ, p ≤ degree V i := fun i _ => degree_lower hv i
  have hsum : (∑ _ : Fin m, p) = m*p := by simp
  have he : (∑ _ : Fin m, p) = ∑ i, degree V i :=
    Nat.le_antisymm (Finset.sum_le_sum hl) (by rw [hsum, ← hi]; exact hd I)
  have hdeg (i : Fin m) : p = degree V i := (Finset.sum_eq_sum_iff_of_le hl).mp he i (Finset.mem_univ _)
  refine ⟨fun i j => (le_degree _ _ _).trans (hdeg i).ge, ?_, I, hi.trans (he.symm.trans hsum)⟩
  have hc : coefficient V p = leading V := by
    ext i j
    simp only [leading, coefficient, Matrix.map_apply, Matrix.of_apply, ← hdeg]
  rwa [hc]

end Rows

theorem atPoint_mul (U : Mat RPoly m m) (V : Mat RPoly m N) (z : ℝ) :
    atPoint (U * V) z = atPoint U z * atPoint V z :=
  Matrix.map_mul (f := evalRingHom z)

theorem rowReduction : RowReduction := by
  intro m p _ hp V hv hd
  obtain ⟨U, hu, hr⟩ := Rows.reduced_exists hp hv
  have h := hu.baseFree hv
  obtain ⟨he, hc, I, hi⟩ := Rows.balanced h hr (fun I => by
    rw [hu.minor_degree]; exact hd I)
  rw [hu.minor_degree] at hi
  refine ⟨U, hu, he, hc, ⟨I, hi⟩, ?_⟩
  intro z
  have ht := baseFree_eval_rank h he z
  refine ⟨ht, Nat.le_antisymm (rank_le_height _) ?_⟩
  rw [atPoint_mul] at ht
  exact ht.ge.trans (rank_mul_le_right _ _)

end CriticalFeedback
