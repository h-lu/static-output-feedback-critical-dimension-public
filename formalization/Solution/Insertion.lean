module

public import Solution.InsertKernel

/-! # Evaluation of the divided deleted form on the last shifted symbols -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem dil_neg_parts (U : Vec n) :
    dil (-1) U = sqV (part 0 U) - scaleV X (sqV (part 1 U)) := by
  funext i
  change (U i).comp (C (-1)*X) = sqSub (evenPart (U i)) - X * sqSub (oddPart (U i))
  rw [map_neg,map_one,neg_one_mul]
  exact negArg_parts _

namespace Move
variable {d : Size} {γ : ℝ} {q : ℕ → ℝ} {x : ℕ → Sample (layout d)}
  {z : SecondData (layout d)} {T : Form (layout d).n}

theorem prior_bounds {s : Lists} (hg : 2 ≤ s.g) :
    (priorG s).natDegree < s.g ∧ (priorG s).coeff 0 = 0 := by
  rw [priorG]
  split
  · rw [monic_X.natDegree_mul (psi_monic _).1,natDegree_X,(psi_monic _).2,coeff_X_mul_zero]
    unfold nC
    exact ⟨by omega,rfl⟩
  rw [mul_assoc,monic_X.natDegree_mul (difference_monic.1.mul (psi_monic _).1),
    difference_monic.1.natDegree_mul (psi_monic _).1,difference_monic.2,natDegree_X,
    (psi_monic _).2,coeff_X_mul_zero]
  unfold nC
  exact ⟨by omega,rfl⟩

theorem fullLimit.insertD (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    insertV T (sqV z.v.Dprev) = dil (-1) z.v.U := by
  have hs := valid hd hm
  obtain ⟨q,x,hf,ht⟩ := h.actual hd hm
  have hg := (hf.insert_lower hs ht).2
  have hu := hf.values.1.dilate hf.tends
  let p : RPoly := X^((layout d).g-1)
  have he := (hf.inputs.plusG hs).insert hg ht (hu.mul (Converges.constant p)) (fun i =>
    (shiftEvaluation d hd hm (q i) (x i) (hf.valid i) (hf.sample i) (hf.ready i).2.2).2.2.2)
  rw [insert_scale] at he
  exact scaleV_cancel (pow_ne_zero _ X_ne_zero) he

theorem fullLimit.insertC (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    (hg : 2 ≤ (layout d).g) :
    insertV T (sqV z.v.Cprev) = scaleV X (insertV T (sqV z.v.Dprev)) := by
  have hs := valid hd hm
  obtain ⟨q,x,hf,ht⟩ := h.actual hd hm
  have hl := (hf.insert_lower hs ht).2
  obtain ⟨hd',hc⟩ := prior_bounds hg
  have hh := (hf.inputs.prior hs hg).mem_insertKer hl ht (by
    intro i
    have hW := (deletionIdentity _ _ _ hs (hf.valid i) (hf.sample i)).2.2.2.2.2.2.2.2
    rw [sampleMW,action_C_mul,insert_scaleM,insert_scale,
      action_insert (fun j hj hn => hW j (Nat.one_le_iff_ne_zero.mpr fun e => hn (e ▸ hc))
        (hj.trans_lt hd')),scaleV_zero_vec,scaleV_zero_vec])
  have hn : C (sign (layout d).g) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have he : insertV T (sqV z.v.Cprev - scaleV X (sqV z.v.Dprev)) = 0 :=
    half_mem (insertKer_cancels T _ _ hn hh)
  rwa [insert_sub,insert_scale,sub_eq_zero] at he

theorem insertion : Insertion := by
  intro d hd hm γ z T h
  have hs := valid hd hm
  obtain ⟨q,x,hf,ht⟩ := h.actual hd hm
  obtain ⟨hF,hG⟩ := hf.insert_lower hs ht
  have hB := (hf.inputs.plusF hs).mem_insertKer hF ht (by
    intro i
    rw [sampleMW,insert_scaleM,(shiftedSymbol d hd hm).2.2.2 _ _ (hf.valid i) (hf.sample i) |>.1,
      scaleV_zero_vec])
  have he := h.insertD hd hm
  rw [dil_neg_parts] at he
  exact ⟨h.part,half_mem hB,he,fun hg => (h.insertC hd hm hg).trans (congrArg (scaleV X) he),
    insertKer_kills (le_sup_left.trans hF),insertKer_kills (le_sup_right.trans hF),
    insertKer_kills (le_sup_left.trans hG),insertKer_kills (le_sup_right.trans hG)⟩

end Move
end CriticalFeedback.Dilation
