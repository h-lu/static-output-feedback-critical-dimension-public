module

public import Solution.ReducedForms
public import Support.Scale

/-! # Weighted node moments of the reduced form equation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)} {w : Fin (ell d) → ℝ}
  {f g : RPoly}

theorem weightP_degree (d : Size) : (weightP d).natDegree ≤ 1 := by
  rw [weightP]
  split
  · apply (natDegree_add_le _ _).trans; simp
  apply (natDegree_sub_le _ _).trans
  exact max_le (by simp) (natDegree_mul_le.trans (by simp))

theorem weight_grade (d : Size) : grade 1 (weightP d) := by
  simpa only [Nat.cast_one] using grade_nat.mpr (weightP_degree d)

theorem moment_congr (h : ∀ i, f.eval (w i) = g.eval (w i)) : momentAt d w f = momentAt d w g :=
  sum_congr rfl fun i _ => by rw [h i]

theorem second.weighted_identity (h : second d γ false z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (Y : Vec (layout d).n) :
    weighted d w z.v.R z.v.S Y = momentAt d w (Q d * test (combined d γ z) Y (deriv Y 1)) := by
  obtain ⟨_,_,_,_,_,he,_⟩ := reducedForms d hd hm _ _ h
  apply moment_congr
  intro i
  rw [he,combined,test_add,test_add,test_add,test_scaleM,test_scaleM,test_scaleM,test_scaleM,test_scaleM]
  simp only [eval_mul,eval_add,eval_C,hw.2,zero_mul,zero_add]
  linear_combination γ * (test z.J₀ Y (deriv Y 1)).eval (w i) * hw.formula hd hm i

theorem second.weighted_coeff (h : second d γ false z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (Y : Vec (layout d).n)
    (hJ : grade ((ell d:ℤ)-2) (test z.J₀ Y (deriv Y 1)))
    (hW : grade ((ell d:ℤ)-2) (test z.W₁ Y (deriv Y 1))) :
    weighted d w z.v.R z.v.S Y = (weightP d).coeff 1 *
      (test z.W₁ Y (deriv Y 1)).coeff (ell d-2) := by
  have hl := ell_ge hd
  have hw' := ((weight_grade d).mul hW).mono (show 1+((ell d:ℤ)-2) ≤ (ell d:ℤ)-1 by omega)
  rw [h.weighted_identity hd hm hw,combined,test_add,test_scaleM,test_scaleM,mul_add,moment_add,
    hw.moment_Q_zero hd hm ((hJ.scale _).mono (by omega)),add_zero,hw.moment_Q hd hm hw',
    show ell d-1 = 1+(ell d-2) by omega,coeff_mul_add_eq_of_natDegree_le (weightP_degree d)
      (grade_nat.mp (hW.mono (by omega)))]

theorem second.weighted_zero (h : second d γ false z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (Y : Vec (layout d).n)
    (hJ : grade ((ell d:ℤ)-2) (test z.J₀ Y (deriv Y 1)))
    (hW : grade ((ell d:ℤ)-3) (test z.W₁ Y (deriv Y 1))) :
    weighted d w z.v.R z.v.S Y = 0 := by
  rw [h.weighted_coeff hd hm hw _ hJ (hW.mono (by omega))]
  rcases hW with hW|hW
  · rw [hW,coeff_zero,mul_zero]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (test z.W₁ Y (deriv Y 1)).natDegree < ell d-2),
    mul_zero]

theorem second.B_moment (h : second d γ false z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) :
    let v := z.v
    momentAt d w (test (variation v.R v.S) v.Bstar (deriv v.Bstar 1)) =
      2*γ * momentAt d w (K d * applyV v.R (deriv v.Bstar 1)) := by
  obtain ⟨_,_,_,_,_,he,_,_,_,_,_,hB⟩ := reducedForms d hd hm _ _ h
  have hh : grade ((ell d:ℤ)-2) (test z.W₁ z.v.Bstar (deriv z.v.Bstar 1)) := (h.testW hd hm (atB _) le_rfl).2
  dsimp only
  rw [he,test_add,test_add,test_scaleM,test_scaleM,test_scaleM,moment_add,moment_add,
    hw.moment_E,hw.moment_Q_zero hd hm hh,zero_add,zero_add]
  rw [test,hB,scaleV_applyV,← moment_scale]
  congr 1
  rw [map_mul]
  ring

theorem weightedTests : WeightedTests := by
  intro d hd hm γ z h w hw
  obtain ⟨ha,hb,hc,he⟩ := testDegrees d hd hm _ _ _ h
  have ht := lam_cases hd hm
  refine ⟨?_,?_,?_,?_,h.B_moment hd hm hw,?_⟩
  · intro j hj
    obtain ⟨hj,_,_,hw'⟩ := ha j hj
    exact h.weighted_zero hd hm hw _ (hj.unsquare (by omega)) (hw'.unsquare (by omega))
  · intro j hj
    obtain ⟨hj,_,_,hw'⟩ := he j hj
    exact h.weighted_zero hd hm hw _ (hj.unsquare (by omega)) (hw'.unsquare (by omega))
  · intro j ht'
    obtain ⟨hj,_,_,hw'⟩ := hb j ht'.le
    exact h.weighted_zero hd hm hw _ (hj.unsquare (by omega)) (hw'.unsquare (by omega))
  · intro j ht'
    obtain ⟨hj,_,_,hw'⟩ := hc j ht'.le
    exact h.weighted_zero hd hm hw _ (hj.unsquare (by omega)) (hw'.unsquare (by omega))
  obtain ⟨hj,_,_,hw'⟩ := hc _ le_rfl
  exact h.weighted_coeff hd hm hw _ (hj.unsquare (by omega)) (hw'.unsquare (by omega))

end CriticalFeedback.Dilation.Move
