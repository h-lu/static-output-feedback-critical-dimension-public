module

public import Solution.CorrectionLimits

/-! # Passing the quadratic cross product equation to the limit -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
variable {a J : ℕ}

@[expose] def scaleR (p : RF) (U : RRow) : RRow := fun j => p*U j

theorem cross_scaleR (p q : RF) (U V : RRow) (j : Fin 3) :
    cross (scaleR p U) (scaleR q V) j = p*q*cross U V j := by
  obtain ⟨k,l,h⟩ := cross_component j
  rw [h,h];simp only [scaleR];ring

theorem dot_scaleR (p : RF) (U V : RRow) : dot (scaleR p U) V = p * dot U V := by
  simp only [scaleR,dot,mul_sum,mul_assoc]

theorem stretch_scaled {lam : ℝ} (hl : lam ≠ 0) (p : RF) (U : RRow) :
    stretch lam ∘ scaleR p U = scaleR (stretch lam p) (stretch lam ∘ U) := by
  funext j
  simp only [stretch_eq hl,Function.comp_apply,scaleR,map_mul]

@[expose] def shiftedNormal (lam : ℝ) (U : RRow) (j : Fin 3) :=
  cross U (stretch lam ∘ U) j / tRF

theorem shifted_scalar {lam : ℝ} (hl : lam ≠ 0) (c : ℝ) (U : RRow) (j : Fin 3) :
    shiftedNormal lam (scaleR (scalar c) U) j = scalar (c^2) * shiftedNormal lam U j := by
  rw [shiftedNormal,stretch_scaled hl,cross_scaleR,stretch_eq hl,stretch_scalar,
    shiftedNormal,stretch_eq hl,scalar,scalar,map_pow,sq,mul_div_assoc]

namespace BadSequence
variable (x : BadSequence a J)

@[expose] def diffR (i : ℕ) (j : Fin 3) :=
  embed (Q a)*stretch x.lam (x.R i 0 j) - embed (E a)*stretch x.lam (x.R i 1 j)
@[expose] def sumR (i : ℕ) (j : Fin 3) :=
  embed (A a)*stretch x.lam (x.R i 0 j) + embed (B a)*stretch x.lam (x.R i 1 j)
@[expose] def diff₀ := normalRhs a x.lam (F a x.Z₀) (G a x.Z₀)
@[expose] def sum₀ (j : Fin 3) := A a * dilate x.lam (F a x.Z₀ j) +
    B a * dilate x.lam (G a x.Z₀ j)

theorem diff_limit (j : Fin 3) : FracLim atTop (fun i => x.diffR i j) (embed (x.diff₀ j)) := by
  rw [diff₀,normalRhs,map_sub,map_mul,map_mul]
  exact ((FracLim.const _ _).mul (x.move_limit 0 j)).sub ((FracLim.const _ _).mul (x.move_limit 1 j))

theorem sum_limit (j : Fin 3) : FracLim atTop (fun i => x.sumR i j) (embed (x.sum₀ j)) := by
  rw [sum₀,map_add,map_mul,map_mul]
  exact ((FracLim.const _ _).mul (x.move_limit 0 j)).add ((FracLim.const _ _).mul (x.move_limit 1 j))

theorem scaled_equation (i : ℕ) (j : Fin 3) (t : ℝ) :
    shiftedNormal x.lam (scaleR (scalar t) (x.H i)) j + scalar (t^2)*x.Z i*x.sumR i j =
      scalar (t^2*x.c i)*x.diffR i j := by
  have he : shiftedNormal x.lam (x.H i) j =
      scalar (x.c i)*x.diffR i j - x.Z i*x.sumR i j :=
    (finiteResidues a J x.D x.lam (x.s i) (x.c i) (x.Y i) x.ha x.hd x.hl.1
      (x.system_det i) (x.constant_det i)).2.2.2.2 j
  rw [shifted_scalar x.hl.1.ne,he,show scalar (t^2*x.c i) = scalar (t^2)*scalar (x.c i) from
    map_mul (algebraMap ℝ RF) _ _]
  ring

variable {x} {t : ℕ → ℝ} {U : RRow} {ρ : ℝ} {e : Leading}

namespace Scaled
variable (h : Scaled x t ρ U)
include h

theorem shifted_limit (j : Fin 3) :
    FracLim atTop (fun i => shiftedNormal x.lam (scaleR (scalar (t i)) (x.H i)) j)
      (shiftedNormal x.lam U j) :=
  (FracLim.cross_limit (u := fun i => scaleR (scalar (t i)) (x.H i))
    (v := fun i => stretch x.lam ∘ scaleR (scalar (t i)) (x.H i))
    (U := U) (V := stretch x.lam ∘ U) h.Hfrac (fun k => (h.Hfrac k).stretch x.hl.1.ne) j).div
    (.const _ _) tRF_ne

theorem perpendicular (k : Fin 2) : dot U (embed ∘ baseRows a x.Z₀ k) = 0 := by
  apply (FracLim.dot_limit (u := fun i => scaleR (scalar (t i)) (x.H i)) (v := fun i => x.R i k)
    (U := U) (V := embed ∘ baseRows a x.Z₀ k) h.Hfrac (x.R_limit k)).eq (.const _ 0)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [dot_scaleR,BadSequence.H,normal_perp,mul_zero]

theorem quadratic (he : represents a x.Z₀ e) :
    ∃ β : ℝ, Tendsto (fun i => (t i)^2*x.c i) atTop (𝓝 β) ∧
      ∀ j, shiftedNormal x.lam U j = scalar β*embed (x.diff₀ j) -
        scalar ρ*x.limitZ e U*embed (x.sum₀ j) := by
  have ht (j : Fin 3) := (h.shifted_limit j).add ((h.Z_limit he).frac.mul (x.sum_limit j))
  have hn : x.diff₀ ≠ 0 := rhs_ne x.ha x.pair x.hl.1.ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨β,hβ⟩ := (ht j).scalar_multiple (c := fun i => (t i)^2*x.c i)
    (x.diff_limit j) (embed_ne_zero.mpr hj) (fun i => x.scaled_equation i j (t i))
  exact ⟨β,hβ,fun k => eq_sub_iff_add_eq.mpr ((ht k).eq
    ((FracLim.real hβ).mul (x.diff_limit k)) (Eventually.of_forall fun i =>
      x.scaled_equation i k (t i)))⟩

theorem cannot_escape (he : represents a x.Z₀ e) (hn : U ≠ 0) : ρ ≠ 0 := by
  intro hr
  obtain ⟨P,hp,hP⟩ := h.polynomial he hr
  have hne : P ≠ 0 := fun hz => hn (by rw [hP,hz];funext i;simp)
  obtain ⟨β,_,hβ⟩ := h.quadratic he
  have ht (k : Fin 2) : dot P (baseRows a x.Z₀ k) = 0 := by
    have hw := h.perpendicular k
    rw [hP,← map_dot] at hw
    exact embed_injective (hw.trans (map_zero _).symm)
  apply x.hl.2.2 _ _ x.pair P hp hne β
  refine ⟨ht 0,ht 1,fun j => embed_injective ?_⟩
  have hm : stretch x.lam ∘ U = embed ∘ moveRow x.lam P := by
    rw [hP];funext i
    simp only [Function.comp_apply,stretch_eq x.hl.1.ne,stretch_embed]
    rfl
  have hb := hβ j
  rw [hr,show scalar 0 = 0 from map_zero (algebraMap ℝ RF),zero_mul,zero_mul,sub_zero,
    shiftedNormal,hm,hP,← map_cross,Function.comp_apply,div_eq_iff tRF_ne] at hb
  rw [hb,map_mul,map_mul,← scalar_eq,tRF,diff₀];ring

end Scaled
end BadSequence
end CriticalFeedback.Reflection
