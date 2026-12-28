module

public import Solution.DerivativeInduction

/-! # Wedge incidence and contraction through the two limits -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k l : ℕ} {U Y : Vec n} {A : Form n} {u y : ℕ → Vec n}
  {M : ℕ → Form n} {p : RPoly}

theorem vlim.zero (h : vlim k y Y) (he : ∀ i, y i = 0) : Y = 0 :=
  funext fun j => (h j).coeffs.unique (CoeffTendsto.const _ 0)
    (Eventually.of_forall fun i => congrFun (he i) j)

theorem mlim.wedge (h : mlim k M A) (hu : vlim l u U) (he : ∀ i, wedgeZero (u i) (M i)) :
    wedgeZero U A := by
  intro i j r
  have ht := (((hu i).coeffs.mul (h j r).coeffs).sub
    ((hu j).coeffs.mul (h i r).coeffs)).add ((hu r).coeffs.mul (h i j).coeffs)
  exact ht.unique (CoeffTendsto.const _ 0) (Eventually.of_forall fun t => he t i j r)

theorem wedgeZero.cancel (h : wedgeZero U (scaleM p A)) (hp : p ≠ 0) : wedgeZero U A := by
  intro i j r
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  have he := h i j r
  change U i * (p*A j r) - U j * (p*A i r) + U r * (p*A i j) = 0 at he
  rw [mul_add,mul_sub,mul_left_comm p,mul_left_comm p,mul_left_comm p]
  exact he

theorem wedgeZero.scale (h : wedgeZero U A) (p : RPoly) : wedgeZero U (scaleM p A) := by
  intro i j r
  change U i * (p*A j r) - U j * (p*A i r) + U r * (p*A i j) = 0
  rw [mul_left_comm _ p,mul_left_comm (U j) p,mul_left_comm (U r) p,← mul_sub,← mul_add,h,mul_zero]

theorem wedgeZero.reflect_square (h : wedgeZero (dil (-1) U) (sqM A)) :
    wedgeZero U (sqM A) := by
  have he (p : RPoly) : dilHom (-1) p = negArg p := by simp [dilHom_def,dilate,negArg]
  intro i j r
  have ht := congrArg (dilHom (-1)) (h i j r)
  change dilHom (-1) (dilHom (-1) (U i) * sqSub (A j r) - dilHom (-1) (U j) * sqSub (A i r)
    + dilHom (-1) (U r) * sqSub (A i j)) = dilHom (-1) 0 at ht
  simp only [map_add,map_sub,map_mul,map_zero] at ht
  simp only [he,negArg_negArg,negArg_sqSub] at ht
  exact ht

theorem wedgeZero.contract (h : wedgeZero U A) (Y : Vec n) (j r : Fin n) :
    applyV U Y * A j r = U j * insertV A Y r - U r * insertV A Y j := by
  rw [applyV_comm]
  simp only [applyV,insertV,vecMul,dotProduct,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := h i j r
  linear_combination Y i * he

theorem wedgeZero.of_insert (h : wedgeZero U A) (hy : insertV A Y = 0)
    (hn : applyV U Y ≠ 0) : A = 0 := by
  ext j r : 1
  apply mul_left_cancel₀ hn
  rw [h.contract,hy]
  simp

theorem sqM_injective : Function.Injective (sqM (n := n)) := by
  intro A B h
  exact Matrix.ext fun i j => sqSub_injective (congrArg (fun M : Form n => M i j) h)

namespace Move
variable {d : Size} {q : ℕ → ℝ} {x : ℕ → Sample (layout d)} {b : Bool}
  {z : SecondData (layout d)} {γ : ℝ}

theorem ActualForms.W_zero (h : ActualForms d b q x z) (hd : d.valid) (hm : d.moving)
    (hα : z.v.α ≠ 0) : z.W₀ = 0 := by
  have hs := valid hd hm
  have hu := h.values.1
  have hi := h.fullW.wedge (hu.dilate h.tends)
    (fun i => (deletionIdentity _ _ _ hs (h.valid i) (h.sample i)).2.2.1)
  have hw := ((hi.cancel (pow_ne_zero _ X_ne_zero)).reflect_square).scale (X^lam d)
  obtain ⟨Y,hY,_⟩ := h.toActual.inputs.plusF hs
  have ht := fun i => (shiftedSymbol d hd hm).2.2.2 _ _ (h.valid i) (h.sample i)
  have hy := (h.fullW.insert hY).zero (fun i => (ht i).1)
  have he := (hu.apply hY).coeffs.unique
    (evaluated_limit h.values.2.2.1 (layout d).f h.targetJ.coeffs)
    (Eventually.of_forall fun i => (ht i).2)
  have hn : applyV z.v.U Y ≠ 0 := he ▸ mul_ne_zero
    (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ X_ne_zero)) (targets hd hm 0).2.2.1
  have hz := hw.of_insert hy hn
  apply sqM_injective
  rw [sqM_zero]
  ext i j : 1
  exact (mul_eq_zero.mp (congrArg (fun M : Form _ => M i j) hz)).resolve_left
    (pow_ne_zero _ X_ne_zero)

end Move
end CriticalFeedback.Dilation
