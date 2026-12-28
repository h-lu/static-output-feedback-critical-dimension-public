module

public import Solution.LeadingException

/-! # A coefficient bound from residues of one sign at the exterior point -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ} {p : RPoly} {t : ℝ}

theorem nodes.left (h : nodes d w) (hd : d.valid) (hm : d.moving) (ho : d.e = 1)
    (i : Fin (ell d)) : -4 < w i := by
  have ht := (node_range hd hm).2 _ (h.2 i)
  rw [ite_eq_left ho] at ht
  exact ht.1

theorem nodes.right (h : nodes d w) (hd : d.valid) (hm : d.moving) (ho : d.e ≠ 1)
    (i : Fin (ell d)) : w i < -1/4 := by
  have ht := (node_range hd hm).2 _ (h.2 i)
  rwa [ite_eq_right ho] at ht

theorem nodes.star_ne (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    starNode d ≠ w i := by
  rw [starNode]
  split
  next ho => exact (h.left hd hm ho i).ne
  next ho => exact (h.right hd hm ho i).ne'

theorem nodes.outside_zero (h : nodes d w) (hd : d.valid) (hm : d.moving) (ht : ∀ i, t ≠ w i)
    (hg : grade ((ell d:ℤ)-1) p) (hs : ∀ i, residue d p (w i) / (t-w i) ≤ 0)
    (he : p.eval t = 0) : p = 0 := by
  rw [h.partial hd hm ht hg] at he
  have h₁ := (mul_eq_zero.mp he).resolve_left (h.E_off hd hm ht)
  have h₂ := (sum_eq_zero_iff_of_nonpos (fun i _ => hs i)).mp h₁
  apply hg.eval_zero h.1
  intro i
  have hi := (div_eq_zero_iff.mp (h₂ i (mem_univ _))).resolve_right (sub_ne_zero.mpr (ht i))
  exact (div_eq_zero_iff.mp hi).resolve_right (h.deriv hd hm i)

theorem outside_ratio (hd : d.valid) (hm : d.moving) (hw : nodes d w) (ht : ∀ i, t ≠ w i) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : RPoly, grade ((ell d:ℤ)-1) p →
      (∀ i, residue d p (w i) / (t-w i) ≤ 0) → coeffNorm p ≤ B * |p.eval t| := by
  let T := {p : RPoly // grade ((ell d:ℤ)-1) p ∧ ∀ i, residue d p (w i) / (t-w i) ≤ 0}
  obtain ⟨B,hb,h⟩ := uniform_ratio (fun p : T => coeffNorm p.val) (fun p => |p.val.eval t|)
    (fun _ => abs_nonneg _) (by
      intro x hp he
      obtain ⟨φ,P,hφ,hP⟩ := compact_scaled (d := ell d) (fun i =>
        (x i).property.1.mono (by omega)) hp (fun _ => le_rfl)
      have hg := grade.limit hP.coeffs (Eventually.of_forall fun i => (x _).property.1.scale _)
      have hz : P.eval t = 0 := abs_eq_zero.mp (tendsto_nhds_unique (hP.at_point t).abs
        ((he.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => by
          simp only [Function.comp_apply,eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos (hp _),
            div_eq_inv_mul])))
      have hs (j) : residue d P (w j) / (t-w j) ≤ 0 := by
        apply le_of_tendsto' (((hP.at_point (w j)).div_const _).div_const _)
        intro i
        rw [eval_mul,eval_C,mul_div_assoc,mul_div_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hp _).le) ((x _).property.2 j)
      have hn := Converges.coeffNorm hP
      rw [hw.outside_zero hd hm ht hg hs hz,coeffNorm_zero] at hn
      apply zero_ne_one (tendsto_nhds_unique hn (tendsto_const_nhds.congr' _))
      exact Eventually.of_forall fun i => by
        dsimp only
        rw [coeffNorm_scale,abs_inv,abs_of_pos (hp _),inv_mul_cancel₀ (hp _).ne'])
  exact ⟨B,hb,fun p hg hs => h ⟨p,hg,hs⟩⟩

@[expose] def smallPoly (d : Size) (b c : RPoly) := if d.e = 1 then c else b

theorem smallPoly_sign (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d,
      coeffNorm (smallPoly d y.b y.c) ≤ B * |(smallPoly d y.b y.c).eval (starNode d)| := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨B,hb,h⟩ := outside_ratio hd hm hw (hw.star_ne hd hm)
  refine ⟨B,hb,?_⟩
  intro y
  unfold smallPoly starNode
  split
  next ho =>
    rw [starNode,ite_eq_left ho] at h
    have hl := y.col.2.1
    rw [lam_eq hd hm,ho,Nat.cast_one] at hl
    apply h _ hl
    intro i
    have ht := y.residues hd hm hw i
    rw [ite_eq_left ho] at ht
    exact div_nonpos_of_nonneg_of_nonpos ht.2.2.2 (sub_nonpos.mpr (hw.left hd hm ho i).le)
  next ho =>
    rw [starNode,ite_eq_right ho] at h
    apply h _ y.col.1
    intro i
    have ht := y.residues hd hm hw i
    rw [ite_eq_right ho] at ht
    exact div_nonpos_of_nonpos_of_nonneg ht.2.2.1 (sub_nonneg.mpr (hw.right hd hm ho i).le)

end CriticalFeedback.Dilation.Move

