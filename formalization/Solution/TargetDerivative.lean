module

public import Solution.TargetShapes

/-! # Displacement derivatives of both targets in their prescribed grades -/
public section
noncomputable section
open Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size}

theorem reversed_difference (n : ℕ) :
    CoeffTendsto (𝓝[≠] (0:ℝ))
      (fun c => C c⁻¹*(reflect n ((P n).comp (X+C c))-reflect n (P n)))
      (reflect n (derivative (P n))) := by
  intro i
  simp only [← reflect_sub,← reflect_C_mul,coeff_reflect]
  exact translation_derivative _ _

theorem mixed_derivative (hd : d.valid) (hm : d.moving) (ho : d.e ≠ 1) :
    reflect (d.L-1) (derivative (P (d.L-1))) = X*sqSub (K d) := by
  obtain ⟨_,hl,he,_⟩ := mixed_shape hd hm ho
  have hh : reflect (d.L-1) (P (d.L-1)) = sqSub (E d) := by rw [he,reflect_P]
  rw [reflect_derivative (P_degree _).le,hh,derivative_sqSub,K,ite_eq_right ho,
    sqSub_sub,sqSub_mul,sqSub_mul,sqSub_mul,sqSub_C,sqSub_two,sqSub_X,
    show d.L-1=2*ell d by omega]
  push_cast
  ring

theorem J_derivative (hd : d.valid) (hm : d.moving) :
    CoeffTendsto (𝓝[≠] (0:ℝ)) (fun c => C c⁻¹*(J d c-J d 0)) (X*sqSub (K d)) := by
  by_cases ho : d.e = 1
  · have he : P d.L = sqSub (E d) := (direct_shape hd hm ho).2.1.symm.trans (shapes hd hm).1
    have hg : derivative (P d.L) = X*sqSub (K d) := by
      rw [he,derivative_sqSub,K,ite_eq_left ho,sqSub_mul,sqSub_two]
      ring
    simp only [J,ho,ite_true,map_zero,add_zero,comp_X,← hg]
    exact translation_derivative _
  simp only [J,ite_eq_right ho,map_zero,add_zero,comp_X,← mixed_derivative hd hm ho]
  exact reversed_difference _

theorem W_derivative (d : Size) :
    CoeffTendsto (𝓝[≠] (0:ℝ)) (fun c => C c⁻¹*(W d c-W d 0)) (dotW d) := by
  by_cases ho : d.e = 1
  · simp only [W,dotW,ho,ite_true,map_zero,add_zero,comp_X]
    exact translation_derivative _
  simp only [W,dotW,ite_eq_right ho,map_zero,add_zero,comp_X]
  apply (reversed_difference d.L).neg.congr
  exact Eventually.of_forall fun _ => by dsimp only;ring

theorem targetDerivative : TargetDerivative := by
  intro d hd hm
  obtain ⟨hj,hw,hc⟩ := shapes hd hm
  refine ⟨hj,hw,hc,(J_derivative hd hm).in_grade ?_,(W_derivative d).in_grade ?_⟩
  · apply Eventually.of_forall
    intro c
    have he := ((targets hd hm c).1.sub (targets hd hm 0).1).scale c⁻¹
    rw [(grades hd hm).1] at he
    exact (grade_nat.mp he).trans (by unfold ell;omega)
  apply Eventually.of_forall
  intro c
  have he := ((targets hd hm c).2.1.sub (targets hd hm 0).2.1).scale c⁻¹
  rw [(grades hd hm).2] at he
  exact grade_nat.mp he

end CriticalFeedback.Dilation.Move
