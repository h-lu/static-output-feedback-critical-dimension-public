module

public import Solution.ScalarEstimates

/-! # The limiting rational direction of the rescaled normal -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (dilHom)
variable {a J : ℕ} {U : RRow} {e : Leading}

theorem dot_Rscale (p : RF) (U V : RRow) : dot U (scaleR p V) = p * dot U V := by
  rw [dot_symm,dot_scaleR,dot_symm V]

theorem scaleR_cross (U V : RRow) (hv : V ≠ 0) (he : cross U V = 0) :
    ∃ w : RF, U = scaleR w V := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  refine ⟨U j / V j,funext fun i => ?_⟩
  rw [scaleR,div_mul_eq_mul_div,eq_div_iff (show V j ≠ 0 from hj),cross_entry U V he,mul_comm]

theorem embed_ne_row {Y : Row} (h : Y ≠ 0) : embed ∘ Y ≠ 0 := fun he =>
  h (funext fun i => embed_injective ((congrFun he i : embed (Y i) = 0).trans (map_zero _).symm))

theorem move_embedded (lam : ℝ) (hl : lam ≠ 0) (P : Row) :
    stretch lam ∘ (embed ∘ P) = embed ∘ moveRow lam P := by
  funext j
  simp only [Function.comp_apply,stretch_eq hl,stretch_embed]
  rfl

theorem shifted_V {lam : ℝ} {P : Row} {b : ℕ} (hl : lam ≠ 0) (hp : rowBound b P)
    (w : RF) (j : Fin 3) :
    shiftedNormal lam (scaleR w (embed ∘ V lam P)) j =
      (w * stretch lam w * embed (W lam P) / scalar lam) * embed (moveRow lam P j) := by
  rw [shiftedNormal,stretch_scaled hl,cross_scaleR,move_embedded lam hl,← map_cross,
    Function.comp_apply]
  have he := congrArg embed (v_cross hp lam j)
  rw [map_mul,← scalar_eq,map_mul,map_mul] at he
  rw [div_eq_iff tRF_ne,div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (scalar_ne.mpr hl),tRF]
  linear_combination w * stretch lam w * he

namespace BadSequence
variable {x : BadSequence a J}

theorem sum_determinant (x : BadSequence a J) (i : ℕ) :
    dot (x.H i) (x.sumR i) = tRF*scalar (x.c i) := by
  have he := x.constant_det i
  rw [determinant_eq x.hl.1.ne] at he
  change embed (A a) * response x.lam (x.R i) 0 +
    embed (B a) * response x.lam (x.R i) 1 = _ at he
  rw [← he,response,response,mul_add,mul_left_comm tRF,mul_div_cancel₀ _ tRF_ne,
    mul_left_comm tRF,mul_div_cancel₀ _ tRF_ne,dot_symm]
  simp only [dot,sumR,H,Function.comp_apply,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem sum₀_eq (he : represents a x.Z₀ e) (j : Fin 3) :
    x.sum₀ j = e.D a x.lam * moveRow x.lam e.P j := by
  rw [sum₀,he.2.1,he.2.2,Leading.D,Dpoly]
  simp only [moveRow,Function.comp_apply,dilate,mul_comp]
  ring

theorem diff₀_eq (he : represents a x.Z₀ e) (j : Fin 3) :
    x.diff₀ j = e.Y a x.lam * moveRow x.lam e.P j := by
  rw [diff₀,normalRhs,he.2.1,he.2.2,Leading.Y,Ypoly]
  simp only [moveRow,Function.comp_apply,dilate,mul_comp]
  ring

namespace AtScale
variable (h : x.AtScale U)
include h

theorem p_perp (he : represents a x.Z₀ e) : dot U (embed ∘ e.P) = 0 := by
  have ht (k : Fin 2) (p : RPoly) (hp : ∀ j, baseRows a x.Z₀ k j = p*e.P j)
      (hn : p ≠ 0) : dot U (embed ∘ e.P) = 0 := by
    have hm := Scaled.perpendicular h k
    have he' : embed ∘ baseRows a x.Z₀ k = scaleR (embed p) (embed ∘ e.P) := by
      funext i
      simp only [Function.comp_apply,hp,map_mul,scaleR]
    rw [he',dot_Rscale] at hm
    exact (mul_eq_zero.mp hm).resolve_left (embed_ne_zero.mpr hn)
  exact he.1.2.2.2.2.2.2.2.2.elim (ht 0 _ he.2.1) (ht 1 _ he.2.2)

theorem moved_perp (he : represents a x.Z₀ e) :
    dot U (embed ∘ moveRow x.lam e.P) = 0 := by
  obtain ⟨β,hβ,_⟩ := h.c_equation he
  have hz : Tendsto (fun i => x.c i / x.s i) atTop (𝓝 0) := by
    have ht := x.s_zero.mul hβ
    rw [zero_mul] at ht
    apply ht.congr'
    exact Eventually.of_forall fun i => by dsimp;field_simp [(x.pos i).ne']
  have hu := FracLim.dot_limit (u := fun i => scaleR (scalar (x.s i)⁻¹) (x.H i))
    (v := x.sumR) (U := U) (V := embed ∘ x.sum₀) (Scaled.Hfrac h) x.sum_limit
  have ht : dot U (embed ∘ x.sum₀) = tRF * algebraMap ℝ RF 0 := by
    apply hu.eq ((FracLim.const _ tRF).mul (FracLim.real hz))
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [dot_scaleR,x.sum_determinant,scalar,scalar,map_inv₀,map_div₀]
    ring
  have hm : embed ∘ x.sum₀ = scaleR (embed (e.D a x.lam)) (embed ∘ moveRow x.lam e.P) := by
    funext i
    simp only [Function.comp_apply,sum₀_eq he,map_mul,scaleR]
  rw [hm,dot_Rscale,map_zero,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (embed_ne_zero.mpr (he.1.DY_ne x.ha x.hl.1.ne).1)

theorem factor (he : represents a x.Z₀ e) : ∃ w, U = scaleR w (embed ∘ V x.lam e.P) := by
  have hv := (pairLimit a x.lam e x.ha x.hl.1 x.hl.2.1 he.1).2.2.1
  apply scaleR_cross _ _ (embed_ne_row hv)
  have ht : cross (embed ∘ e.P) (embed ∘ moveRow x.lam e.P) =
      scaleR tRF (embed ∘ V x.lam e.P) := by
    rw [← map_cross]
    funext j
    rw [Function.comp_apply,← (v_bounds he.1.P_bound x.lam j).1,map_mul]
    rfl
  funext j
  apply mul_left_cancel₀ tRF_ne
  have hw := cross_triple U (embed ∘ e.P) (embed ∘ moveRow x.lam e.P) j
  rw [h.p_perp he,h.moved_perp he,zero_mul,zero_mul,sub_zero,ht] at hw
  rw [Pi.zero_apply,mul_zero,← hw]
  obtain ⟨k,l,hc⟩ := cross_component j
  rw [hc,hc];simp only [scaleR];ring

end AtScale
end BadSequence
end CriticalFeedback.Reflection
