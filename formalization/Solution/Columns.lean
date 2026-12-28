module

public import Solution.Positive
public import Support.Polynomials

/-! # Real coefficient matrices and full frames of two or three columns -/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {n m p : ℕ}

theorem coeff_column (Y : Mat ℝ n m) (j : Fin m) (i : Fin n) :
    (column Y j).coeff i.val = Y i j := by
  rw [column,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro k _ h
    simp [coeff_monomial,show k.val ≠ i.val from fun e => h (Fin.ext e)]
  · simp

theorem column_degree (Y : Mat ℝ n m) (j : Fin m) (hn : 0 < n) :
    (column Y j).natDegree < n := by
  apply lt_of_le_of_lt (b := n-1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le
  exact fun i _ => (natDegree_monomial_le _).trans (by omega)

theorem column_coefficients (Y : Mat ℝ n m) (j : Fin m) (f : RPoly)
    (hf : f.natDegree < n) (he : ∀ i, f.coeff i.val = Y i j) : column Y j = f := by
  ext i
  by_cases hi : i < n
  · exact (coeff_column _ _ ⟨i,hi⟩).trans (he _).symm
  · rw [coeff_eq_zero_of_natDegree_lt ((column_degree Y j (by omega)).trans_le (by omega)),
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]

theorem column_mul (Y : Mat ℝ n m) (D : Mat ℝ m p) (j : Fin p) (hn : 0 < n) :
    column (Y * D) j = ∑ k, C (D k j) * column Y k := by
  apply column_coefficients
  · apply lt_of_le_of_lt (b := n-1) ?_ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (column_degree _ _ hn))
  · intro i
    rw [finsetSum_coeff,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_C_mul,coeff_column,mul_comm]

theorem frame_iff_column {Y : Mat ℝ n m} (hn : 0 < n) :
    Frame Y ↔ ∀ v : Fin m → ℝ, (∑ j, C (v j) * column Y j) = 0 → v = 0 := by
  have he (v : Fin m → ℝ) : (∑ j, C (v j) * column Y j) = 0 ↔ Y *ᵥ v = 0 := by
    let D : Mat ℝ m 1 := .of fun j _ => v j
    rw [← show column (Y * D) 0 = ∑ j, C (v j) * column Y j from column_mul Y D 0 hn]
    constructor
    · intro he
      funext i
      change (Y * D) i 0 = 0
      rw [← coeff_column (Y*D) 0 i,he,coeff_zero]
    · intro hv
      exact column_coefficients _ _ _ (by simpa using hn) (fun i =>
        (coeff_zero _).trans (congrFun hv i).symm)
  rw [frame_iff_injective]
  change Function.Injective Y.toLin' ↔ _
  rw [injective_iff_map_eq_zero Y.toLin']
  simp only [he, Matrix.toLin'_apply]

theorem frame_iff_pair {Y : Mat ℝ n 2} (hn : 0 < n) :
    Frame Y ↔ Independent (column Y 0) (column Y 1) := by
  rw [frame_iff_column hn]
  simp only [Fin.sum_univ_two]
  constructor
  · intro h a b he
    have ht := h ![a,b] he
    exact ⟨congrFun ht 0,congrFun ht 1⟩
  · intro h v hv
    obtain ⟨ha,hb⟩ := h _ _ hv
    funext i
    fin_cases i
    · exact ha
    · exact hb

theorem frame_iff_triple {Y : Mat ℝ n 3} (hn : 0 < n) :
    Frame Y ↔ Triple (column Y 0) (column Y 1) (column Y 2) := by
  rw [frame_iff_column hn]
  simp only [Fin.sum_univ_three]
  constructor
  · intro h a b c he
    have ht := h ![a,b,c] he
    exact ⟨congrFun ht 0,congrFun ht 1,congrFun ht 2⟩
  · intro h v hv
    obtain ⟨ha,hb,hc⟩ := h _ _ _ hv
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

theorem column_dot (Y : Mat ℝ (n+1) m) (i j : Fin m) :
    coeffDot n (column Y i) (column Y j) = (Yᵀ * Y) i j := by
  rw [coeffDot,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  simp only [coeff_column,transpose_apply]

theorem orthonormal_pair {f g : RPoly} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (h : Independent f g) :
    ∃ D : Mat ℝ 2 2, D.det ≠ 0 ∧
      let u := C (D 0 0) * f + C (D 1 0) * g
      let v := C (D 0 1) * f + C (D 1 1) * g
      u.natDegree ≤ n ∧ v.natDegree ≤ n ∧ Independent u v ∧
      coeffDot n u u = 1 ∧ coeffDot n v v = 1 ∧ coeffDot n u v = 0 := by
  let Y : Mat ℝ (n+1) 2 := .of fun i j => ![f.coeff i.val,g.coeff i.val] j
  have he := column_coefficients Y 0 f (Nat.lt_succ_of_le hf) (fun _ => rfl)
  have he' := column_coefficients Y 1 g (Nat.lt_succ_of_le hg) (fun _ => rfl)
  have hy : Frame Y := (frame_iff_pair (Nat.succ_pos n)).mpr (by rw [he,he']; exact h)
  obtain ⟨D,hd,hD⟩ := normalize_frame hy
  rw [orthFrames_real] at hD
  have hcol (j : Fin 2) : column (Y*D) j = C (D 0 j) * f + C (D 1 j) * g := by
    rw [column_mul _ _ _ (Nat.succ_pos _),Fin.sum_univ_two,he,he']
  refine ⟨D,hd,?_⟩
  dsimp only
  rw [← hcol, ← hcol, column_dot, column_dot, column_dot,
    show (Y*D)ᵀ * (Y*D) = 1 from hD]
  exact ⟨Nat.le_of_lt_succ (column_degree _ _ (Nat.succ_pos _)),
    Nat.le_of_lt_succ (column_degree _ _ (Nat.succ_pos _)),
    (frame_iff_pair (Nat.succ_pos _)).mp (hy.mul hd),by simp,by simp,by simp⟩

end CriticalFeedback
