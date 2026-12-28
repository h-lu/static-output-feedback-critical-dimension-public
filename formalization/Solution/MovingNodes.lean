module

public import Solution.TargetDerivative

/-! # Exact degrees and real nodes for both moving presentations -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {l : ℕ}

theorem direct_polys (hd : d.valid) (hm : d.moving) (ho : d.e = 1) :
    P d.L = sqSub (E d) ∧ P (d.L-1) = X*sqSub (Q d) := by
  obtain ⟨_,hj,hw,_⟩ := direct_shape hd hm ho
  obtain ⟨he,hq,_⟩ := shapes hd hm
  rw [hj] at he
  rw [hw,lam_eq hd hm,ho,pow_one] at hq
  exact ⟨he,hq⟩

theorem node_degrees (hd : d.valid) (hm : d.moving) :
    (E d).Monic ∧ (E d).natDegree = ell d ∧ (Q d).natDegree = ell d-lam d := by
  rw [lam_eq hd hm]
  by_cases ho : d.e = 1
  · obtain ⟨he,hq⟩ := direct_polys hd hm ho
    have hl := (direct_shape hd hm ho).1
    have hdE := P_degree d.L
    have hdQ := P_degree (d.L-1)
    have hQ : sqSub (Q d) ≠ 0 := right_ne_zero_of_mul (hq ▸ (P_shape _).1.ne_zero)
    rw [he,sqSub_degree] at hdE
    rw [hq,natDegree_X_mul hQ,sqSub_degree] at hdQ
    have hh : (E d).natDegree = ell d := by omega
    refine ⟨?_,hh,by omega⟩
    have ht := P_top d.L
    rw [he,hl,coeff_sqSub_even] at ht
    exact show (E d).coeff (E d).natDegree = 1 by rw [hh,ht]
  obtain ⟨h,hl,he,hq⟩ := mixed_shape hd hm ho
  rw [h,Nat.sub_zero,he,hq,natDegree_neg,hl,Nat.add_sub_cancel]
  exact ⟨(reverseP_monic _).1,(reverseP_monic _).2,reverseP_odd_degree _⟩

@[expose] def directNode (i : Fin l) := -((positiveNode i)^2)

theorem directNode_inj : Function.Injective (directNode (l := l)) := by
  intro i j h
  exact positiveNode_inj ((sq_eq_sq₀ (positiveNode_between i).1.le
    (positiveNode_between j).1.le).mp (neg_inj.mp h))

theorem directNode_bounds (i : Fin l) : -4 < directNode i ∧ directNode i < 0 := by
  obtain ⟨hp,hq⟩ := positiveNode_between i
  unfold directNode
  constructor <;> nlinarith

theorem directNode_zero {p : RPoly} (he : P (2*l) = sqSub p) (i : Fin l) :
    p.eval (directNode i) = 0 := by
  have hz : axis (P (2*l)) (positiveNode i) = 0 := P_node _
  have hs : (Complex.I*(positiveNode i:ℂ))^2 = Complex.ofRealHom (directNode i) := by
    rw [mul_pow,Complex.I_sq]
    simp [directNode]
  rw [he,axis,sqSub,eval₂_comp,eval₂_pow,eval₂_X,hs,eval₂_at_apply] at hz
  exact (map_eq_zero_iff _ Complex.ofReal_injective).mp hz

theorem node_range (hd : d.valid) (hm : d.moving) :
    (∃ w, nodes d w) ∧ ∀ z : ℝ, (E d).eval z = 0 →
      if d.e = 1 then -4 < z ∧ z < 0 else z < -1/4 := by
  have he := (node_degrees hd hm).2.1
  have hp : 0 < ell d := lt_of_lt_of_le (by decide : 0 < 2) (ell_ge hd)
  by_cases ho : d.e = 1
  · have hE := (direct_polys hd hm ho).1
    rw [(direct_shape hd hm ho).1] at hE
    have hz := directNode_zero hE
    refine ⟨⟨directNode,directNode_inj,hz⟩,fun z h => ?_⟩
    obtain ⟨i,rfl⟩ := ((roots_saturated he hp directNode_inj hz).2 _).mp h
    rw [ite_eq_left ho]
    exact directNode_bounds i
  obtain ⟨_,hl,hE,_⟩ := mixed_shape hd hm ho
  rw [hl,Nat.add_sub_cancel] at hE
  have hz (i : Fin (ell d)) : (E d).eval (reverseNode i) = 0 := by rw [hE,reverseNode_zero]
  refine ⟨⟨reverseNode,reverseNode_inj,hz⟩,fun z h => ?_⟩
  obtain ⟨i,rfl⟩ := ((roots_saturated he hp reverseNode_inj hz).2 _).mp h
  rw [ite_eq_right ho]
  exact reverseNode_lt i

end CriticalFeedback.Dilation.Move
