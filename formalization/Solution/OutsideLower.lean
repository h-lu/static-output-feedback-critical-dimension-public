module

public import Solution.ResidueSquare

/-! # The first column cannot disappear at the exceptional exterior point -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback
variable {l : ℕ} {p : ℕ → RPoly}

theorem converge_of_norm_zero (hg : ∀ i, Dilation.grade l (p i))
    (h : Tendsto (fun i => coeffNorm (p i)) atTop (𝓝 0)) : PolyLimit l p 0 := by
  exact ⟨by simp,Eventually.of_forall fun i => Dilation.grade_nat.mp (hg i),
    Dilation.coeffs_of_close h fun i => by rw [sub_zero]⟩

namespace Dilation
variable {n : ℕ}

theorem constV_kill (ρ : Fin n → ℝ) (Y : Vec n) (h : applyV (constV ρ) Y = 0) (j : ℕ) :
    applyV (constV ρ) (deriv Y j) = 0 := by
  induction j with
  | zero => rwa [deriv_zero]
  | succ j ih =>
    have ht := derivative_applyV (constV ρ) (deriv Y j)
    have hd : deriv (constV ρ) 1 = 0 := by funext i; simp [deriv,constV]
    rw [hd,ih,derivative_zero,show applyV 0 (deriv Y j) = 0 by simp [applyV],zero_add] at ht
    rw [deriv_succ,ht.symm]

theorem vanish_top {w : Fin l → ℝ} {E : RPoly} (hm : E.Monic) (he : E.natDegree = l)
    (hw : Function.Injective w) (hz : ∀ i, E.eval (w i) = 0) {R : Vec n} (hr : gradeV l R)
    (hv : ∀ j i, (R j).eval (w i) = 0) : R = scaleV E (constV (vCoeff R l)) := by
  have hc := hm.coeff_natDegree
  rw [he] at hc
  funext j
  apply sub_eq_zero.mp
  have hg := grade_nat.mpr he.le
  have hs := (hr j).sub (show grade l (E * C ((R j).coeff l)) by
    rw [mul_comm]
    exact hg.scale _)
  apply (hs.drop (by rw [coeff_sub,coeff_mul_C,hc,one_mul,sub_self])).eval_zero hw
  intro i
  rw [eval_sub,hv,eval_mul,hz,zero_mul,sub_zero]

namespace Move
variable {d : Size} {x : ℕ → Family d} {w : Fin (ell d) → ℝ}

theorem Family.node_R_sq (y : Family d) (hd : d.valid) (hm : d.moving) (ho : d.e = 1)
    (hw : nodes d w) (i : Fin (ell d)) (j : Fin (layout d).n) :
    (y.c.eval (w i) * (y.z.v.R j).eval (w i))^2 =
      -w i * (y.b.eval (w i) * y.c.eval (w i)) * ((y.z.v.S j).eval (w i))^2 := by
  have hf := y.node hd hm hw i
  have hc := y.col.2.2.2
  rw [ite_eq_left ho] at hf hc
  have h := y.lim.node_det hd hm (reducedForms d hd hm _ _ y.lim).2.2.1 hw i y.z.v.Cstar (unitV j)
  rw [hc.1,hc.2.1,applyV_unitV,applyV_unitV,eval_neg,eval_mul,eval_X,sub_eq_zero] at h
  rw [← h,hf.1]
  ring

theorem vanish_R_nodes (hd : d.valid) (ho : equalOdd d) (hw : nodes d w)
    (hb : PolyLimit (ell d) (fun i => (x i).b) 0)
    {U : Vec (layout d).n} (hu : vlim (layout d).h (fun i => (x i).z.v.U) U)
    (j : Fin (layout d).n) (i : Fin (ell d)) : (part 0 U j).eval (w i) = 0 := by
  have hm : d.moving := .inl ho.1
  have hc : PolyLimit (max (Q d).natDegree (ell d)) (fun i => (x i).c) (Q d) := by
    have ht := (Converges.constant (Q d)).sub hb
    rw [sub_zero] at ht
    rw [show (fun i => (x i).c) = fun i => Q d - (x i).b from funext fun i => by
      have hl := (x i).linear
      rw [ite_eq_left ho.1.1] at hl
      rw [← hl,add_sub_cancel_left]]
    exact ht
  have hb' := hb.at_point (w i)
  rw [eval_zero] at hb'
  have hc' := hc.at_point (w i)
  have h₁ := (hc'.mul ((hu.part 0 j).at_point (w i))).pow 2
  have h₂ := ((hb'.mul hc').const_mul (-w i)).mul (((hu.part 1 j).at_point (w i)).pow 2)
  rw [zero_mul,mul_zero,zero_mul] at h₂
  apply (mul_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique (h₁.congr' _) h₂))).resolve_left
    (hw.Q_ne hd hm i)
  exact Eventually.of_forall fun k => (x k).node_R_sq hd hm ho.1.1 hw i j

theorem no_vanishing_b (hd : d.valid) (ho : equalOdd d) (hw : nodes d w)
    (hb : PolyLimit (ell d) (fun i => (x i).b) 0)
    {U A : Vec (layout d).n} {l : ℕ} (hu : vlim (layout d).h (fun i => (x i).z.v.U) U)
    (ha : vlim l (fun i => (x i).z.v.rows.A) A) : False := by
  have hm : d.moving := .inl ho.1
  have hA : 0 < nA (layout d) := by
    rw [nA,layout_O ho.1]
    have := ho.1.2.1
    dsimp only
    omega
  have hr := hu.part 0
  have he : applyV (part 0 U) (deriv A (nA (layout d))) = E d := by
    apply (hr.apply (ha.deriv _)).coeffs.unique (CoeffTendsto.const _ _)
    exact Eventually.of_forall fun i => (reducedForms d hd hm _ _ (x i).lim).2.2.2.2.2.2.1
  have hz : applyV (part 0 U) A = 0 := by
    apply (hr.apply ha).coeffs.unique (CoeffTendsto.const _ _)
    refine Eventually.of_forall fun i => ?_
    have h := ((endpoints d hd hm _ _ _ (x i).lim).2.2.2.2.1 _ _ (atA _) 0 hA).1
    rw [deriv_zero] at h
    exact h
  have hg := hr.grade
  rw [(ho.dims hd).2.2.2.1,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hg
  obtain ⟨hM,hL,_⟩ := node_degrees hd hm
  have hv := vanish_top hM hL hw.1 hw.2 hg (vanish_R_nodes hd ho hw hb hu)
  rw [hv,scaleV_applyV] at he hz
  have hk := (mul_eq_zero.mp hz).resolve_left hM.ne_zero
  rw [constV_kill _ _ hk,mul_zero] at he
  exact hM.ne_zero he.symm

theorem lower_b (hd : d.valid) (ho : equalOdd d) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : Family d, m ≤ |y.b.eval (-4)| := by
  have hm : d.moving := .inl ho.1
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  have hl := hw.left hd hm ho.1.1
  obtain ⟨B,hB,h⟩ := outside_ratio hd hm hw (fun i => (hl i).ne)
  obtain ⟨R,hR,hr⟩ := A_bound hd hm
  obtain ⟨M,hM,ht⟩ := uniform_ratio (fun _ : Family d => 1) (fun y => |y.b.eval (-4)|)
    (fun _ => abs_nonneg _) (by
      intro x _ hx
      simp only [div_one] at hx
      have ht := hx.const_mul B
      rw [mul_zero] at ht
      have hb := converge_of_norm_zero (fun i => (x i).grades.1)
        (squeeze_zero (fun _ => coeffNorm_nonneg _) (fun i => h _ (x i).col.1 (by
          intro j
          have hj := (x i).residues hd hm hw j
          rw [ite_eq_left ho.1.1] at hj
          exact div_nonpos_of_nonneg_of_nonpos hj.2.2.1 (sub_nonpos.mpr (hl j).le))) ht)
      obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (x i).lim.Ugrade)
        (fun i => (endpoints d hd hm _ _ _ (x i).lim).1)
      obtain ⟨ψ,A,hψ,ha⟩ := normV_compact hR (fun i =>
        ((x (φ i)).lim.row_hyp hd hm hw (atA _)).gy) (fun i => hr _ _ (x _).lim)
      exact no_vanishing_b (x := x ∘ φ ∘ ψ) hd ho hw
        (hb.along (hφ.comp hψ).tendsto_atTop) (hu.along hψ) ha)
  exact ⟨M⁻¹,inv_pos.mpr hM,fun y => (inv_le_iff_one_le_mul₀' hM).mpr (ht y)⟩

end Move
end Dilation
end CriticalFeedback
