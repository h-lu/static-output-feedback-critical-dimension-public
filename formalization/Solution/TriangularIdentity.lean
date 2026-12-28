module

public import Solution.EvenHigh
public import Solution.ExactScale
public import Support.Separation

/-! # The reciprocal triangular identity at the reflection parameter -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

open CriticalFeedback.Dilation (reflect_extra)
variable {x : Core}

theorem dil_minus (p : RPoly) : dilate (-1) p = negArg p := by simp [dilate,negArg]

theorem Esharp_unit (ha : 1 ≤ a) : (Esharp a).eval 0 = 1 := by
  rw [Esharp,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,← E_degree ha,coeff_natDegree]
  exact (hat_monic _).leadingCoeff

theorem unitFactor_zero (ha : 1 ≤ a) : (unitFactor a).eval 0 = μ a := by
  simp [unitFactor,Esharp_unit ha]

theorem triangular_direct (ha : 1 ≤ a) (x : Core) :
    E a*x.D a (-1) + B a*x.Y a (-1) = negArg x.h := by
  rw [Core.D,Core.Y,Dpoly,Ypoly,dil_minus]
  linear_combination negArg x.h * AB_identity ha

theorem reverse_B (ha : 1 ≤ a) : reflect (r a+1) (B a) = -unitFactor a := by
  have hr : 2 ≤ r a := by unfold r d;omega
  have hq : reflect (r a+1) (Q a) = X^3*Qsharp a := by
    rw [show r a+1=r a-2+3 by omega,reflect_extra (Q_degree ha).le,Qsharp]
  have he : reflect (r a+1) (C (μ a)*X*E a) = C (μ a)*Esharp a := by
    rw [show r a+1=1+r a by omega,mul_assoc,reflect_C_mul,reflect_mul _ _ natDegree_X.le
      (E_degree ha).le,reflect_one_X,one_mul,Esharp]
  rw [B,reflect_sub,hq,he,unitFactor,neg_sub]

theorem Core.ok.triangular (hx : x.ok e) (ha : 1 ≤ a) :
    Esharp a*x.barD e a (-1) =
      unitFactor a*x.barY e a (-1)+X^(2*r a+1)*hSharp e x := by
  have h := congrArg (reflect (r a+e.M a)) (triangular_direct ha x)
  have h₁ : reflect (r a+e.M a) (B a*x.Y a (-1)) = -unitFactor a*x.barY e a (-1) := by
    rw [show r a+e.M a=r a+1+(e.M a-1) by have := e.M_pos a;omega,
      reflect_mul _ _ (B_degree ha).le (hx.Y_bound ha (-1)),reverse_B ha,barY]
  have h₂ : reflect (r a+e.M a) (negArg x.h) = X^(2*r a+1)*hSharp e x := by
    rw [show r a+e.M a=e.ℓ+(2*r a+1) by unfold Grades.M;omega,
      reflect_extra (show (negArg x.h).natDegree ≤ e.ℓ by rw [negArg_degree];exact hx.1),hSharp]
  rw [reflect_add,reflect_mul _ _ (E_degree ha).le (hx.D_bound ha (-1)),h₁,h₂] at h
  rw [Esharp,barD]
  linear_combination h

theorem FiniteData.ok.hSharp_ne (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hr : l.rigid a e) : (hSharp e l.core).eval 0 ≠ 0 := by
  obtain ⟨he,_,_,_,_,c,hc,hy⟩ := hr
  let j := e.p₀ a/2
  have hj : 2*j = e.p₀ a := hg.p_even ha he
  have hb := hg.basis_bounds ha
  have hL := (sizes ha).2.2.2.2.2.1
  have hh : (negArg l.core.h).natDegree ≤ e.ℓ := by rw [negArg_degree];exact hl.1.1
  have hk := hl.1.2.1
  have ht : (hat j).natDegree = 2*j := (hat_degree _).trans (by omega)
  have hh' : (hat j*negArg l.core.h).natDegree ≤ 2*(L a-1) :=
    natDegree_mul_le.trans (by omega)
  have hk' : (hat j*negArg l.core.k).natDegree < 2*L a :=
    natDegree_mul_le.trans_lt (by rw [negArg_degree];omega)
  have h := congrArg (fun p : RPoly => meet (hat j*p)) hy
  change meet (hat j*l.Y a) = meet (hat j*(C c*hat j)) at h
  rw [mul_left_comm _ (C c),meet_scale,meet_hat ht.le,← ht,(hat_monic j).coeff_natDegree,
    FiniteData.Y,Core.Y,Ypoly,dil_minus,dil_minus,mul_sub,meet_sub,Q,E,
    mul_comm (hat (L a-1)),mul_comm (hat (L a)),← mul_assoc,← mul_assoc (hat j) (negArg _),
    meet_hat hh',meet_hat hk'.le,coeff_eq_zero_of_natDegree_lt hk',sub_zero,
    show 2*(L a-1)=2*j+e.ℓ by omega,coeff_mul_add_eq_of_natDegree_le ht.le hh,
    ← ht,(hat_monic j).coeff_natDegree,one_mul,mul_one] at h
  rw [hSharp,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,h]
  exact hc

end CriticalFeedback.Reflection
