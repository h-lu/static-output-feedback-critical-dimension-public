module

public import Solution.CrossCoefficient

/-! # The signed boundary expansion, including the single G shift -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℝ} {x : Sample s}

theorem tail_to_test (s : Lists) (q : ℝ) (x : Sample s) :
    let Y := deriv (rowTable s q x).C (nC s)
    X^(s.g+(s.g+2)) * test (MW s q x) (sqV Y) (sqV (deriv Y 1)) =
      C ((aC s*δ q^nC s)^2) *
        test (MW s q x) (tailRow s x.rows.G 0) (tailRow s x.rows.G 1) := by
  dsimp only
  have h₀ := tailRow_scale s q x 0
  have h₁ := tailRow_scale s q x 1
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at h₀ h₁
  rw [deriv_succ _ (nC s)] at h₁
  rw [pow_add, mul_assoc,← test_scale_right,← test_scale_left,h₀,h₁,test_scale_left,
    test_scale_right,← mul_assoc,← map_mul,sq]

theorem tail_coefficient (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    (hb : x.β = 1) (hj : 0 < jBase s) :
    (test (MW s q x) (tailRow s x.rows.G 0) (tailRow s x.rows.G 1)).coeff (s.w₀+2*jBase s) =
    sign s.g / q^s.pow * (tailTerm s q x 0 + tailTerm s q x 1) := by
  have hw := hs.w₀.2
  have hg := hs.2.1
  have hl := hs.2.2.2
  have hh := hs.h_pos
  have he : s.w₀+2*jBase s = s.h+jBase s-1+(s.g-1) := by unfold jBase at *;omega
  rw [test_tail hs hq hx hb,coeff_add,residual_top_zero hs hq hx,zero_add,he,
    coeff_X_pow_mul,cross_sum hs hq hx hj,crossTerm_eq hs hq,crossTerm_eq hs hq,mul_add]

theorem signed_delta (s : Lists) (hq : validQ q) :
    δ q^(2*(nC s:ℤ)-1) = (δ q^nC s)^2 / δ q := by
  rw [zpow_sub₀ hq.delta,mul_comm (2:ℤ),_root_.zpow_mul,zpow_natCast,zpow_one]
  norm_cast

theorem boundaryExpansion : BoundaryExpansion := by
  intro d hd hm s q x hq hx _ hb
  refine ⟨vander_ne s hq,?_⟩
  have hs : s.valid := valid hd hm
  have hj : 0 < jBase s := jBase_pos hd hm
  have he : s.w₀+2*jBase s = d.L-4+(s.g+(s.g+2)) := by
    have hw := hs.w₀.2
    have hl := hs.2.2.2
    have hp := hd.L_four
    have hw' := hs.w
    have hL : s.wGrade = d.L := (grades hd hm).2
    unfold jBase
    omega
  have ht := congrArg (fun f : RPoly => f.coeff (s.w₀+2*jBase s)) (tail_to_test s q x)
  rw [coeff_C_mul,tail_coefficient hs hq hx hb hj,he,coeff_X_pow_mul] at ht
  rw [ht,signed_delta s hq]
  unfold aC
  ring

end CriticalFeedback.Dilation.Move

