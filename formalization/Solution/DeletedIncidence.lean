module

public import Solution.DeletedForms

/-! # The two vanishing properties of a deleted form -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n k l a b : ℕ} {q c : ℝ} {H : Generators n} {U : Vec n}

theorem delForm.F (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ k) :
    insertV (delForm k l q H c) (step q H.F r) = 0 := by
  funext i
  apply mul_left_cancel₀ (pow_ne_zero (ν k l) (X_ne_zero (R := ℝ)))
  rw [delForm.insert_eq _ hn hf hg,Pi.zero_apply,mul_zero]
  let u : Fin n := ⟨r-1,by omega⟩
  let v : Fin n := ⟨k+l,by omega⟩
  have hu : u.val = r-1 := rfl
  have hv : v.val = k+l := rfl
  have he : (delMat k l q H (step q H.F r) (unitV i)).det = 0 := by
    apply det_zero_of_row_eq (show u ≠ v by omega)
    rw [delMat_F _ _ u (by omega),delMat_first _ _ v hv,hu,Nat.sub_add_cancel hr]
  rw [he,mul_zero]

theorem delForm.G (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ l) :
    insertV (delForm k l q H c) (step q H.G r) = 0 := by
  funext i
  apply mul_left_cancel₀ (pow_ne_zero (ν k l) (X_ne_zero (R := ℝ)))
  rw [delForm.insert_eq _ hn hf hg,Pi.zero_apply,mul_zero]
  let u : Fin n := ⟨k+(r-1),by omega⟩
  let v : Fin n := ⟨k+l,by omega⟩
  have hu : u.val = k+(r-1) := rfl
  have hv : v.val = k+l := rfl
  have he : (delMat k l q H (step q H.G r) (unitV i)).det = 0 := by
    apply det_zero_of_row_eq (show u ≠ v by omega)
    rw [delMat_G _ _ u (by omega) (by omega),delMat_first _ _ v hv,
      show u.val-k+1 = r by omega]
  rw [he,mul_zero]

theorem sumTwo {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → RPoly)
    (i j : ι) (hij : i ≠ j) (h : ∀ t, t ≠ i → t ≠ j → f t = 0) :
    ∑ u, f u = f i + f j := by
  rw [← Finset.sum_subset (subset_univ ({i,j} : Finset ι)) (fun u _ hu => by
    simp only [mem_insert,mem_singleton,not_or] at hu;exact h u hu.1 hu.2)]
  simp [hij]

theorem delForm.wedgeZero (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (hF : ∀ r, 1 ≤ r → r ≤ k → applyV U (step q H.F r) = 0)
    (hG : ∀ r, 1 ≤ r → r ≤ l → applyV U (step q H.G r) = 0) :
    wedgeZero U (delForm k l q H c) := by
  intro i j t
  let u : Fin n := ⟨k+l,by omega⟩
  let v : Fin n := ⟨k+l+1,by omega⟩
  have hu : u.val = k+l := rfl
  have hv : v.val = k+l+1 := rfl
  have he := alternating_dependence U (unitV t) (delMat k l q H (unitV i) (unitV j))
  rw [sumTwo _ u v (by omega),del_update₁ _ _ _ u hu,del_update₂ _ _ _ hn v hv,
    delMat_first _ _ u hu,delMat_last _ _ v hv,del_swap (unitV t) _ hn,
    applyV_unitV,applyV_unitV,applyV_unitV] at he
  · apply mul_left_cancel₀ (pow_ne_zero (ν k l) (X_ne_zero (R := ℝ)))
    rw [mul_zero,mul_add,mul_sub,mul_left_comm _ (U i),mul_left_comm _ (U j),
      mul_left_comm _ (U t),delForm.clear hn hf hg,delForm.clear hn hf hg,delForm.clear hn hf hg]
    linear_combination C c * he
  · intro r hr hs
    rcases lt_or_ge r.val k with h|h
    · rw [delMat_F _ _ r h,hF _ (by omega) (by omega),mul_zero]
    · rw [delMat_G _ _ r h (by omega),hG _ (by omega) (by omega),mul_zero]

end CriticalFeedback.Dilation
