module

public import Solution.BoundaryZeros

/-! # Removing the first Hankel entry without dividing by a minor -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
open Bridge
variable {s n : ℕ} {q c : ℝ} {G : Graph}

theorem one_entry (A B : Mat RF (s+1) (s+1))
    (h : ∀ i j, i ≠ 0 ∨ j ≠ 0 → A i j = B i j) :
    A.det - B.det = (A 0 0 - B 0 0) * (lowerCorner A).det := by
  have he (j : Fin (s+1)) : A.submatrix Fin.succ j.succAbove =
      B.submatrix Fin.succ j.succAbove := Matrix.ext fun i _ => h _ _ (.inl i.succ_ne_zero)
  rw [det_succ_row_zero,det_succ_row_zero,← sum_sub_distrib,
    sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [← he]
    simp [lowerCorner,sub_mul]
  intro j _ hj
  rw [he,h _ _ (.inr hj),sub_self]

theorem H_away (q c : ℝ) (G : Graph) [NeZero n] (i j : Fin n) (h : i ≠ 0 ∨ j ≠ 0) :
    bigH n q c G i j = bigH n q c (noFirst G) i j := by
  rw [H_apply,H_apply,anti,anti]
  simp only [ne_eq,Fin.ext_iff,Fin.val_zero] at h
  simp only [noFirst,ite_eq_right (show i.val+j.val ≠ 0 by omega)]

theorem noFirst_corner (s : ℕ) (q c : ℝ) (G : Graph) :
    lowerCorner (bigH (s+1) q c G) = lowerCorner (bigH (s+1) q c (noFirst G)) :=
  Matrix.ext fun i _ => H_away q c G _ _ (.inl i.succ_ne_zero)

theorem noFirst_difference (hq : q ≠ 0) (s : ℕ) (G : Graph) (c : ℝ) :
    liftedDet (bigH (s+1) q c G) - liftedDet (bigH (s+1) q c (noFirst G)) =
      coverHom (G.b 0) * liftedDet (lowerCorner (bigH (s+1) q c G)) := by
  rw [det_lift,det_lift,one_entry, lift_corner,det_lift]
  · simp [liftMat,H_apply,anti,sg,sign,twist_zero hq,noFirst]
  intro i j h
  simp only [liftMat,Matrix.add_apply,Matrix.map_apply,H_away q c G i j h]

theorem lastEntry : LastEntry := by
  intro d l s _ hl _ q c G hq hg
  have he := hg.2.2.2.2
  rw [hl] at he
  rw [← he,← mul_sub,noFirst_difference hq.1.ne,subst_cover,map_mul,cover_embed,mul_assoc]
  rfl

end CriticalFeedback.Dilation
