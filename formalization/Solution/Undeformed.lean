module

public import Solution.CrossAlgebra

/-! # The two polynomial quotients and the undeformed normal equation -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {lam : ℝ} {U f g : Row}

theorem dot_move_zero (h : dot U f = 0) (lam : ℝ) : (dot U (moveRow lam f)).eval 0 = 0 := by
  calc
    _ = (dot U f).eval 0 := by simp [dot,moveRow,dilate,eval_comp,eval_finsetSum]
    _ = 0 := by rw [h,eval_zero]

theorem dot_quot (hu : gradeV (2*(d a:ℤ)) U) (hf : rowBound (d a) f)
    (h : dot U f = 0) (lam : ℝ) :
    ∃ H : RPoly, X*H = dot U (moveRow lam f) ∧ H.natDegree ≤ r a := by
  let V := moveRow lam f - scaleV (C (lam^d a)) f
  have hg : gradeV ((d a:ℤ)-1) V := by
    intro j
    have ht := grade_nat.mpr (hf j)
    change grade _ (dilHom lam (f j) - C (lam^d a) * f j)
    exact ((ht.dilHom lam).sub (ht.scale _)).drop (by
      rw [coeff_sub,coeff_dilHom,coeff_C_mul,sub_self])
  have he : dot U (moveRow lam f) = applyV U V := by
    change applyV U f = 0 at h
    rw [show V = _ from rfl,applyV_sub,applyV_scaleV,h,mul_zero,sub_zero]
    rfl
  have hd : X ∣ dot U (moveRow lam f) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact dot_move_zero h _
  obtain ⟨H,hH⟩ := hd
  refine ⟨H,hH.symm,grade_nat.mp ?_⟩
  have ht := hu.apply hg
  rw [← he,hH,← pow_one (X : RPoly)] at ht
  exact ht.strip.mono (by unfold r;omega)

theorem undeformed : Undeformed := by
  intro a ha lam f g hp
  dsimp only
  have hu : gradeV (2*(d a:ℤ)) (cross f g) := by
    rw [two_mul]
    exact cross_grade (gradeV_nat.mpr hp.1) (gradeV_nat.mpr hp.2.1)
  obtain ⟨h,hh,hd⟩ := dot_quot hu hp.1 (cross_dot_l f g) lam
  obtain ⟨k,hk,kd⟩ := dot_quot hu hp.2.1 (cross_dot_r f g) lam
  refine ⟨h,k,hh,hk,hd,kd,fun c hc => ?_⟩
  have hq : A a * h + B a * k = A a * (C c * E a) + B a * (C c * Q a) := by
    rw [hc];linear_combination -C c * AB_identity ha
  obtain ⟨rfl,rfl⟩ := AB_inj ha hd ((natDegree_C_mul_le _ _).trans (E_degree ha).le) hq
  refine ⟨rfl,rfl,cross_dot_l _ _,cross_dot_r _ _,fun j => ?_⟩
  rw [cross_move,cross_triple,← hk,← hh,normalRhs]
  simp only [moveRow,Function.comp_apply]
  ring

end CriticalFeedback.Reflection
