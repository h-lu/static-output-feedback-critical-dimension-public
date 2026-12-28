module

public import Solution.NodeMoments

/-! # Vanishing of tested leading forms and of the first moment -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {n k j : ℕ} {Y R S : Vec n} {b : ℤ}

theorem gradeV.saving (h : gradeV k R) (hy : gradeV b Y)
    (hk : ∀ i < j, applyV R (deriv Y i) = 0) :
    grade ((k:ℤ)+b-2*j) (applyV R (deriv Y j)) := by
  by_cases hb : 0 ≤ b
  · lift b to ℕ using hb
    exact factorialSaving _ _ _ _ _ _ h hy hk
  have h0 : Y = 0 := funext fun i => (hy i).resolve_right (by omega)
  rw [h0]
  have hd : deriv (0 : Vec n) j = 0 := by
    clear hk
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [deriv_succ,ih]
      exact funext fun _ => map_zero derivative
  exact .inl (by rw [hd,applyV_zero])

theorem kills.next (h : kills R S Y j)
    (he : applyV R (deriv Y j) = 0 ∧ applyV S (deriv Y j) = 0) : kills R S Y (j+1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
  · exact h i hi
  exact he

theorem part_sqM_odd (p : RPoly) (A : Form n) :
    mpart 1 (scaleM p (sqM A)) = scaleM (oddPart p) A := by
  ext i j : 1
  change oddPart (p*sqSub (A i j)) = _
  rw [oddPart_mul,evenPart_sqSub,oddPart_sqSub,mul_zero,zero_add]
  rfl

namespace Move
variable {d : Size} {γ : ℝ} {u : Bool} {z : SecondData (layout d)}
  {T : Vec (layout d).n} {a : ℤ}

theorem tested.W (h : tested d z T k a b) (hb : b ≤ -2-(lam d:ℤ)) (hj : k ≤ j) :
    let V := deriv T j
    grade ((ell d:ℤ)-1) (test z.W₀ V (deriv V 1)) ∧
    grade ((ell d:ℤ)-2) (test z.W₁ V (deriv V 1)) := by
  obtain ⟨_,_,h₀,h₁⟩ := h j hj
  exact ⟨h₀.unsquare (by omega),h₁.unsquare (by omega)⟩

theorem second.testW (hz : second d γ u z) (hd : d.valid) (hm : d.moving)
    (ht : atRow z.v T k) (hj : k ≤ j) :
    let V := deriv T j
    grade ((ell d:ℤ)-1) (test z.W₀ V (deriv V 1)) ∧
    grade ((ell d:ℤ)-2) (test z.W₁ V (deriv V 1)) := by
  obtain ⟨ha,hb,hc,he⟩ := testDegrees d hd hm _ _ _ hz
  have := lam_cases hd hm
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha.W (by omega) hj
  · exact hb.W (by omega) hj
  · exact hc.W (by omega) hj
  exact he.W (by omega) hj

theorem second.test_zero (hz : second d γ u z) (hd : d.valid) (hm : d.moving)
    (ht : atRow z.v T k) (hj : k ≤ j) (hk : kills z.v.R z.v.S T (j+1)) :
    let V := deriv T j
    let V' := deriv V 1
    test z.J₀ V V' = 0 ∧ test z.W₀ V V' = 0 ∧
    ∀ w, nodes d w → momentAt d w (applyV z.v.R V'^2 - X * applyV z.v.S V'^2) = 0 := by
  obtain ⟨hW,hW'⟩ := hz.testW hd hm ht hj
  obtain ⟨h₀,h₁⟩ := twoForms d hd hm _ _ _ hz
  obtain ⟨hr,hs⟩ := hk j (Nat.lt_succ_self j)
  let V := deriv T j
  let V' := deriv V 1
  have he := congrArg (fun A => test A V V') h₀
  change applyV z.v.R V = 0 at hr
  change applyV z.v.S V = 0 at hs
  rw [test_scaleM,test_wedge,hr,hs,zero_mul,zero_mul,sub_zero,mul_zero,
    test_add,test_scaleM,test_scaleM] at he
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨hJ,hW⟩ := hw.no_relation hd hm hW he.symm
  refine ⟨hJ,hW,?_⟩
  intro w hw
  have hf := congrArg (fun A => test A V (deriv V 1)) h₁
  rw [derivativeSquare _ _ _ _ hr hs,test_add,test_add,test_add,test_scaleM,test_scaleM,
    test_scaleM,test_scaleM,part_sqM_odd,test_scaleM,hJ,hW,mul_zero,mul_zero,mul_zero,
    add_zero,add_zero] at hf
  change momentAt d w (applyV z.v.R (deriv V 1)^2 - X*applyV z.v.S (deriv V 1)^2) = 0
  rw [hf,moment_add,hw.moment_E,hw.moment_Q_zero hd hm hW',zero_add]

end Move
end CriticalFeedback.Dilation
