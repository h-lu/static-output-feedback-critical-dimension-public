module

public import Solution.OutsideLower

/-! # Exceptional interpolation on the two columns perpendicular to the leading row -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)}

theorem second.S_pos (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    0 < normV z.v.S := by
  refine (normV_nonneg _).lt_of_ne (fun hn => ?_)
  have he := (reducedForms d hd hm _ _ h).2.2.2.2.2.2.2.1
  rw [normV_eq_zero.mp hn.symm,applyV_comm,applyV_zero] at he
  exact (node_degrees hd hm).1.ne_zero he.symm

theorem outer_test_bound (hd : d.valid) (ho : equalOdd d) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d,
      |(test (interpolant d y.γ y.z) y.z.v.Cstar y.z.v.Dstar).eval (-4)| ≤ B * normV y.z.v.S := by
  have hm : d.moving := .inl ho.1
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨R,hR,hr⟩ := CD_bound hd hm
  obtain ⟨M,hM,h⟩ := small_row_bound hd hm
  obtain ⟨B,hB,ht⟩ := compact_bound (fun y : Family d =>
    |(test (interpolant d y.γ y.z) (deriv (unitRow y.z.v.rows.C) (nC (layout d)))
      y.z.v.Dstar).eval (-4)|) (by
      intro x
      obtain ⟨φ,U,A,hφ,_,ha⟩ := family_compact hd hm x
      obtain ⟨ψ,Y,hψ,hy⟩ := normV_compact zero_lt_one (u := fun i => unitRow (x (φ i)).z.v.rows.C)
        (fun i => ((x (φ i)).lim.row_hyp hd hm hw (atC _)).gy.scale _) (fun i => unitRow_le _)
      obtain ⟨η,Z,hη,hz⟩ := normV_compact hR (fun i =>
        ((x (φ (ψ i))).lim.row_hyp hd hm hw (atD _)).gy) (fun i => (hr _ _ (x _).lim).2)
      have hp := (ha.along (hψ.comp hη)).test ((hy.along hη).deriv (nC (layout d)))
        (hz.deriv (nD (layout d)))
      exact ⟨_,_,hφ.comp (hψ.comp hη),(hp.at_point (-4)).abs⟩)
  refine ⟨B*M,by positivity,fun y => ?_⟩
  have hn := normV_nonneg y.z.v.rows.C
  have he := mul_le_mul_of_nonneg_left (ht y) hn
  rw [← abs_of_nonneg hn,← abs_mul,← eval_C (x := (-4:ℝ)) (a := normV y.z.v.rows.C),
    ← eval_mul,← test_scale_left,← deriv_scale,scale_unitRow] at he
  apply he.trans
  rw [eval_C,abs_of_nonneg hn,mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h _ _ y.lim).1 ho.1.1) hB.le

theorem Family.outer_test (y : Family d) (hd : d.valid) (ho : equalOdd d) :
    (E d).eval (-4) * (test (interpolant d y.γ y.z) y.z.v.Cstar y.z.v.Dstar).eval (-4) =
      2*κ d*y.γ*(y.b.eval (-4)*y.c.eval (-4)-4*(y.e.eval (-4))^2) := by
  have hm : d.moving := .inl ho.1
  obtain ⟨_,_,hc,he,hk⟩ := leadingException d hd ho _ _ y.lim
  have hp := (nodeRule d hd hm).2.2.2.2.1
  rw [starNode,ite_eq_left ho.1.1] at hp
  have hz := (reducedForms d hd hm _ _ y.lim).2.2.2.2.1
  have hu := y.col.2.2.2
  rw [ite_eq_left ho.1.1] at hu
  have ht := congrArg (fun A => (test A y.z.v.Cstar y.z.v.Dstar).eval (-4)) hz
  rw [test_scaleM,test_scaleM,test_wedge,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1] at ht
  simp only [eval_mul,eval_C,eval_sub,eval_neg,eval_X] at ht
  rw [interpolant_equal ho,test_sub,test_scaleM,hk _ _ hc he,mul_zero,sub_zero,combined,
    test_add,test_scaleM,test_scaleM,eval_add,eval_mul,hp,zero_mul,zero_add,eval_mul,eval_C]
  linear_combination κ d * y.γ * ht

theorem equalEstimate : EqualEstimate := by
  intro d hd ho
  obtain ⟨B,hB,hh⟩ := outer_test_bound hd ho
  obtain ⟨m,hm,hl⟩ := lower_b hd ho
  obtain ⟨a,ha,ha',ha₀⟩ := strict_residue hd ho
  refine ⟨(|(E d).eval (-4)|+1)*B,m,a,by positivity,hm,ha,ha',?_⟩
  intro γ z hz b c e hc
  let y : Family d := ⟨γ,z,b,c,e,hz,hc⟩
  refine ⟨?_,ha₀ y,hl y⟩
  have ht := mul_le_mul_of_nonneg_left (hh y) (abs_nonneg ((E d).eval (-4)))
  rw [← abs_mul,y.outer_test hd ho,abs_mul,abs_mul,mul_assoc] at ht
  have hk : 1 ≤ |2*κ d| := (by linarith [κ_large hd] : 1 ≤ 2*κ d).trans (le_abs_self _)
  apply le_trans (le_mul_of_one_le_left (by positivity) hk)
  apply ht.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg hB.le (normV_nonneg _))

end CriticalFeedback.Dilation.Move
