module

public import Solution.EvenDeterminant

/-! # Equations and the sharp norm ratio in the even case -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem even_equations {m f x y : ℝ} (hm : m ≠ 0) (hf : f ≠ 0) (hy : y ≠ 0)
    (h : reflectionDet (evenP m f (affine x y)) (evenQ m f (affine x y)) = 0) :
    y/f = m + x/y ∧ (x/y = 0 ∨ 1 = m*(y/f)*(3+(x/y)*(y/f))) := by
  have h₁ := congrArg (fun p : RPoly => p.eval 1) h
  have h₂ := congrArg (fun p : RPoly => p.eval 2) h
  norm_num [reflectionDet,evenP,evenQ,affine,negArg,eval_comp,eval_add,eval_sub,eval_mul,
    eval_pow] at h₁ h₂
  have hA : x*f + (m*f-y)*y = 0 := by
    apply mul_left_cancel₀ hm
    linear_combination h₁/6 - h₂/12
  have hB : m*x*(x+3*f)+(m*f-y)*f = 0 := by linear_combination -2*h₁/3 + h₂/12
  constructor
  · field_simp
    linarith
  by_cases hx : x = 0
  · left;rw [hx,zero_div]
  right
  have hc : f^2 = m*y*(3*f+x) := by
    apply mul_left_cancel₀ hx
    linear_combination f*hA-y*hB
  field_simp
  linarith

theorem FiniteData.ok.even_norm (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : l.δ a e = 3) {j : ℕ} (hj : 2*j = e.p₀ a) {f : ℝ} {q : RPoly}
    (hq : q.natDegree ≤ 1) (hz : l.Z a = C f*hat (j-1) + q*hat j) :
    meetSq (l.u*l.core.w) = -f*l.η.leadingCoeff*l.core.w.leadingCoeff := by
  have hb := (hg.basis_bounds ha).1
  have ht := hl.test_degree ha hg (by omega)
  have hs : (l.test*q).natDegree < 2*j := natDegree_mul_le.trans_lt (by omega)
  have hu : Even e.j := by
    have h := hg.pR ha
    have := Nat.odd_iff.mp e.R_odd
    rw [Nat.even_iff];omega
  have hp : l.test.natDegree = 2*(j-1) := by omega
  rw [hl.projection ha hg hd,hz,mul_add,meet_add,mul_left_comm,meet_scale,meet_hat hp.le,
    ← hp,coeff_natDegree,hl.test_leading ha hg (by omega),hu.neg_one_pow,
    ← mul_assoc l.test q,meet_hat hs.le,coeff_eq_zero_of_natDegree_lt hs]
  ring

theorem evenHigh : EvenHigh := by
  intro a e l ha hg hl he hd j
  have hj : 2*j = e.p₀ a := hg.p_even ha he
  have hb := (hg.basis_bounds ha).1
  obtain ⟨f,x,y,hy,hz,_,hs,hy'⟩ := hl.even_pair ha hg he hj
  have hn := hl.even_linear ha hg (by omega) (by omega) hy hz
  have ht : l.δ a e = 3 := by by_contra hh;exact hn (hs (by omega))
  have hm := hl.even_norm ha hg ht hj (affine_degree _ _) hz
  have hf : f ≠ 0 := by
    intro h
    rw [h,neg_zero,zero_mul,zero_mul] at hm
    exact (degreeErrors _ _ _ ha hg hl).1.ne hm.symm
  have hk := hl.even_pure ha hg he ht (by omega) (affine_degree _ _) hy hz
  obtain ⟨hA,hB⟩ := even_equations (mu_pos a).ne' hf hn hk
  refine ⟨f,x,y,hf,hn,ht,hy,hA,hB,?_⟩
  have hu := leadingCoeff_ne_zero.mpr hl.u_ne
  have hw := leadingCoeff_ne_zero.mpr hl.w_ne
  have hp := hl.top_equation ha hg (by omega)
  rw [← hy' ht] at hp
  have hr : 1/(μ a*(y/f)) = meetSq (l.u*l.core.w) /
      (l.u.leadingCoeff*l.core.w.leadingCoeff)^2 := by
    rw [hm]
    have hμ := (mu_pos a).ne'
    field_simp
    linear_combination -hp
  refine ⟨hr,?_⟩
  rw [hr,← leadingCoeff_mul]
  exact norm_min (mul_ne_zero hl.u_ne hl.w_ne) ((hl.uw_degree ha hg (by omega)).trans (by omega))

theorem even_obstruction {j : ℕ} {σ z : ℝ} (ha : 1 ≤ a) (hj : j+1 ≤ L a)
    (hz : z = μ a+σ) (hs : σ = 0 ∨ 1 = μ a*z*(3+σ*z))
    (hl : Astar j ≤ 1/(μ a*z)) : False := by
  obtain ⟨ha₀,ha₁⟩ := astar_bounds j
  have hA : 0 < Astar j := by linarith
  have hp := one_div_pos.mp (hA.trans_le hl)
  have he := (le_one_div hA hp).mp hl
  rw [one_div] at he
  obtain ⟨hu,_,ht⟩ := evenBound a j _ ha hj hp he
  have hm := mu_three ha
  rcases hs with h|h
  · rw [hz,h,add_zero] at hu
    nlinarith
  have hk : μ a*z*(3-μ a*z) + (μ a*z)^3/(μ a)^2 = 1 := by
    rw [h,show σ = z-μ a by linarith]
    have hn := (mu_pos a).ne'
    field_simp
    ring
  exact ht.ne hk

theorem FiniteData.ok.even_rigid (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) (he : Even e.ℓ) :
    l.rigid a e := by
  have hd : l.δ a e < 2 := by
    by_contra! hn
    have hh := (degreeErrors _ _ _ ha hg hl).2.2.2.2
    obtain ⟨f,x,y,_,_,_,_,hz,hs,_,hb⟩ := evenHigh _ _ _ ha hg hl he (by omega)
    have hm := hg.basis_bounds ha
    exact even_obstruction ha (by omega) hz hs hb
  obtain ⟨h,hu,hw,ht⟩ := hl.even_small ha hg he hd
  have hy := hl.dY ha hg
  have hc := hl.1.w_bound
  have hk := hl.2.2.1
  unfold errU at hu
  unfold errW at hw
  exact ⟨he,h,by omega,by omega,by omega,ht⟩

end CriticalFeedback.Reflection
