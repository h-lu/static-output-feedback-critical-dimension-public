module

public import Solution.PrefixChange

/-! # Exact prefix determinants with two independent triangular blocks -/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation

variable {m k l : ℕ} (q c ε : ℝ)

@[expose] def changeBlock (k l : ℕ) : Mat RPoly (k+l) (k+l) :=
  Matrix.of fun i j =>
    if i.val < k then
      if j.val < k then C (co q i.val j.val)*(X-C c)^j.val else 0
    else if j.val < k then 0 else C (co q (i.val-k) (j.val-k))*(X-C c)^(j.val-k)

theorem det_changeBlock (k l : ℕ) :
    (changeBlock q c k l).det =
      C (q^(k.choose 3 + l.choose 3)) * (X-C c)^ν k l := by
  rw [det_of_isLowerTriangular,Fin.prod_univ_add]
  · simp [changeBlock,co_diag,prod_mul_distrib,prod_pow_eq_pow_sum,
      sum_fin_val,choose_sum,ν,pow_add]
    ring
  · intro i j hij
    change i.val < j.val at hij
    simp only [changeBlock,of_apply]
    split_ifs <;> first | rfl | rw [co_above q (by omega),C_0,zero_mul]

theorem shifted_eq (H : Generators m) (h : k+l=m) :
    shiftedDet k q c H = (X-C c)^ν k l *
      (C (q^(k.choose 3 + l.choose 3)) *
        listMinor q c 1 H (Fin.val : Fin k → ℕ) (Fin.val : Fin l → ℕ)) := by
  subst m
  rw [mul_left_comm,← mul_assoc,← det_changeBlock,list_as_selected rfl,← Matrix.det_mul,
    shiftedDet]
  apply congrArg Matrix.det
  ext i j : 1
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    rw [Matrix.mul_apply,Fin.sum_univ_add]
    simp [changeBlock,selected,initial,catIndices,rowAt,entry,transform]
  | inr i =>
    rw [Matrix.mul_apply,Fin.sum_univ_add]
    simp [changeBlock,selected,initial,catIndices,rowAt,entry,transform]

theorem selected_scale (H : Generators m) (f : Fin m → Bool) (r : Fin m → ℕ) :
    (selected q c ε H f r).det = C (ε^(∑ i, r i)) * (selected q c 1 H f r).det := by
  rw [← prod_pow_eq_pow_sum,map_prod,← det_mul_column]
  simp [selected,entry]

theorem prefix_eq (H : Generators m) (h : k+l=m) :
    prefixPoly k l q c H =
      C (q^(k.choose 3 + l.choose 3)) *
        listMinor q c 1 H (Fin.val : Fin k → ℕ) (Fin.val : Fin l → ℕ) := by
  rw [prefixPoly,shifted_eq q c H h,
    mul_divByMonic_cancel_left _ ((monic_X_sub_C c).pow _)]

theorem prefixIdentity : PrefixIdentity := by
  intro d _ q c ε H hq k l h
  rw [prefix_eq q c H h,shifted_eq q c H h,← mul_assoc (C (_ / _)),← map_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ hq.1.ne)]
  refine ⟨rfl,?_⟩
  rw [list_as_selected h,selected_scale,list_as_selected h,cat_sum _ _ h,sum_fin_val,
    sum_fin_val,ν]

end CriticalFeedback.Dilation
