module

public import Solution.ColumnGrades

/-! # Rank loss of the two columns at every node -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {u : Bool} {z : SecondData (layout d)}
  {b c e : RPoly} {w : Fin (ell d) → ℝ}

theorem second.reduced (h : second d γ u z) (hd : d.valid) (hm : d.moving) (hw : z.W₀ = 0) :
    scaleM (E d) z.J₀ = scaleM (C (-2)) (wedge z.v.R z.v.S) ∧
    variation z.v.R z.v.S = scaleM (E d) z.J₁ + scaleM (Q d) z.W₁ + scaleM (C γ*K d) z.J₀ := by
  obtain ⟨ha,hb⟩ := twoForms d hd hm _ _ _ h
  rw [hw,scaleM_zero_form,add_zero] at ha
  rw [hw,sqM_zero,scaleM_zero_form,mpart_zero,scaleM_zero_form,add_zero] at hb
  exact ⟨ha.symm,hb⟩

theorem second.node_det (h : second d γ u z) (hd : d.valid) (hm : d.moving) (hw : z.W₀ = 0)
    (hn : nodes d w) (i : Fin (ell d)) (T V : Vec (layout d).n) :
    (applyV z.v.R T).eval (w i) * (applyV z.v.S V).eval (w i) -
    (applyV z.v.S T).eval (w i) * (applyV z.v.R V).eval (w i) = 0 := by
  have he := congrArg (fun A => test A T V) (h.reduced hd hm hw).1
  rw [test_scaleM,test_scaleM,test_wedge] at he
  have ht := congrArg (Polynomial.eval (w i)) he
  simp only [eval_mul,hn.2,zero_mul,eval_C,eval_sub] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)

theorem columns.node (hc : columns d z.v b c e) (h : second d γ u z) (hd : d.valid) (hm : d.moving)
    (hw : z.W₀ = 0) (hn : nodes d w) (i : Fin (ell d)) :
    let t := w i
    if d.e = 1 then b.eval t * c.eval t = -t * e.eval t ^ 2 ∧
      b.eval t+c.eval t = z.v.β * (Q d).eval t
    else b.eval t * c.eval t = -e.eval t ^ 2 ∧
      c.eval t+t*b.eval t = z.v.β * (Q d).eval t := by
  have he := h.node_det hd hm hw hn i z.v.Cstar z.v.Dstar
  obtain ⟨_,_,_,hc⟩ := hc
  dsimp only
  split
  next ho =>
    rw [ite_eq_left ho] at hc
    obtain ⟨hr,hs,ht,hv,hb⟩ := hc
    rw [hr,hs,ht,hv,eval_neg,eval_mul,eval_X] at he
    refine ⟨by linear_combination -he,?_⟩
    rw [← eval_add,hb,eval_mul,eval_C]
  next ho =>
    rw [ite_eq_right ho] at hc
    obtain ⟨hr,hs,ht,hv,hb⟩ := hc
    rw [hr,hs,ht,hv,eval_neg] at he
    refine ⟨by linear_combination he,?_⟩
    simpa only [eval_add,eval_mul,eval_X,eval_C] using congrArg (Polynomial.eval (w i)) hb

theorem columns.zero (hc : columns d z.v b c e) (h : second d γ u z) (hd : d.valid) (hm : d.moving)
    (hw : z.W₀ = 0) (hb : z.v.β = 0) : b = 0 ∧ c = 0 ∧ e = 0 := by
  obtain ⟨w,hn⟩ := (node_range hd hm).1
  have hh (i : Fin (ell d)) : b.eval (w i) = 0 ∧ e.eval (w i) = 0 := by
    have ht := hc.node h hd hm hw hn i
    have hw := hn.negative hd hm i
    simp only [hb,zero_mul] at ht
    split at ht
    · obtain ⟨he,hs⟩ := ht
      rw [show c.eval (w i) = -b.eval (w i) by linarith] at he
      have hz : b.eval (w i) = 0 := by nlinarith [mul_nonneg (neg_pos.mpr hw).le (sq_nonneg (e.eval (w i)))]
      rw [hz,zero_mul] at he
      exact ⟨hz,sq_eq_zero_iff.mp ((mul_eq_zero.mp he.symm).resolve_left (neg_pos.mpr hw).ne')⟩
    obtain ⟨he,hs⟩ := ht
    rw [show c.eval (w i) = -(w i*b.eval (w i)) by linarith] at he
    have hz : e.eval (w i) = 0 := by nlinarith [mul_nonneg (neg_pos.mpr hw).le (sq_nonneg (b.eval (w i)))]
    rw [hz,zero_pow (by decide : 2 ≠ 0),neg_zero,mul_neg,neg_eq_zero,← mul_assoc,
      mul_comm (b.eval _),mul_assoc,← sq] at he
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hw.ne),hz⟩
  obtain ⟨hb',_,he,hc⟩ := hc
  have h₁ := hb'.eval_zero hn.1 (fun i => (hh i).1)
  have h₂ := (he.mono (by omega : (ell d:ℤ)-1-lam d ≤ (ell d:ℤ)-1)).eval_zero hn.1 (fun i => (hh i).2)
  refine ⟨h₁,?_,h₂⟩
  split at hc <;> simpa only [h₁,hb,map_zero,mul_zero,zero_mul,zero_add,add_zero] using hc.2.2.2.2

end CriticalFeedback.Dilation.Move
