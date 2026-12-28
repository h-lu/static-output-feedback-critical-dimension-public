module

public import Solution.EqualEstimate

/-! # The small column at the zero of the weight, in all three moving cases -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem apply_eval_le (t : ℝ) (U Y : Vec n) :
    |(applyV U Y).eval t| ≤ evalNorm t U * evalNorm t Y := by
  apply le_of_sq_le_sq _ (mul_nonneg (evalNorm_nonneg _ _) (evalNorm_nonneg _ _))
  simp only [sq_abs,mul_pow,evalNorm_sq,applyV,eval_finsetSum,eval_mul]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => (U i).eval t) (fun i => (Y i).eval t)

theorem deriv_eval_bound (n a j : ℕ) (t : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ Y : Vec n, gradeV a Y → evalNorm t (deriv Y j) ≤ B * normV Y := by
  let T := {Y : Vec n // gradeV a Y ∧ normV Y ≤ 1}
  obtain ⟨B,hB,h⟩ := compact_bound (fun y : T => evalNorm t (deriv y.val j)) (by
    intro x
    obtain ⟨φ,Y,hφ,hy⟩ := normV_compact zero_lt_one (fun i => (x i).property.1)
      (fun i => (x i).property.2)
    exact ⟨_,_,hφ,(hy.deriv j).evalNorm t⟩)
  refine ⟨B,hB,fun Y hy => ?_⟩
  have ht := mul_le_mul_of_nonneg_left (h ⟨unitRow Y,hy.scale _,unitRow_le _⟩) (normV_nonneg Y)
  rw [mul_comm B]
  change normV Y * evalNorm t (deriv (unitRow Y) j) ≤ normV Y * B at ht
  convert ht using 1
  rw [← abs_of_nonneg (normV_nonneg Y),← eval_C (x := t) (a := normV Y),← evalNorm_scale,
    ← deriv_scale,scale_unitRow]

namespace Move
variable {d : Size}

theorem regular_small (hd : d.valid) (hm : d.moving) (hn : ¬equalOdd d) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d,
      |y.γ| * |(smallPoly d y.b y.c).eval (starNode d)| ≤ B * normV y.z.v.S := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨M,hM,h⟩ := combinedBound d hd hm
  obtain ⟨R,hR,hr⟩ := small_row_bound hd hm
  let s := layout d
  obtain ⟨A,hA,ha⟩ := deriv_eval_bound s.n (2*nC s+yDef d) (nC s) (starNode d)
  obtain ⟨B,hB,hb⟩ := deriv_eval_bound s.n (2*nD s+yDef d) (nD s) (starNode d)
  refine ⟨M*max A B*R,by positivity,fun y => ?_⟩
  have hk : |y.γ| * evalNorm (starNode d) y.z.v.S ≤ M := ((h _ _ y.lim).2.2.1 hn).2.2
  have ht (Y : Vec s.n) (he : evalNorm (starNode d) Y ≤ max A B * (R * normV y.z.v.S)) :
      |y.γ| * |(applyV y.z.v.S Y).eval (starNode d)| ≤ M*max A B*R*normV y.z.v.S := by
    apply (mul_le_mul_of_nonneg_left (apply_eval_le _ _ _) (abs_nonneg _)).trans
    rw [← mul_assoc]
    exact (mul_le_mul hk he (evalNorm_nonneg _ _) hM.le).trans_eq (by ring)
  have hc := y.col.2.2.2
  unfold smallPoly
  split
  next ho =>
    rw [ite_eq_left ho] at hc
    rw [← hc.2.1]
    exact ht _ ((ha _ (y.lim.row_hyp hd hm hw (atC _)).gy).trans
      (mul_le_mul (le_max_left _ _) ((hr _ _ y.lim).1 ho) (normV_nonneg _) (by positivity)))
  next ho =>
    rw [ite_eq_right ho] at hc
    rw [← hc.2.2.2.1]
    have h₀ : d.e = 0 := by have := hd.2.2.1; omega
    exact ht _ ((hb _ (y.lim.row_hyp hd hm hw (atD _)).gy).trans
      (mul_le_mul (le_max_right _ _) ((hr _ _ y.lim).2 h₀) (normV_nonneg _) (by positivity)))

theorem exceptional_small (hd : d.valid) (ho : equalOdd d) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d,
      |y.γ| * |(smallPoly d y.b y.c).eval (starNode d)| ≤ B * normV y.z.v.S := by
  obtain ⟨B,m,a,hB,hm,ha,ha',h⟩ := equalEstimate d hd ho
  have hp := sub_pos.mpr ha'
  refine ⟨B/((1-a)*m),by positivity,fun y => ?_⟩
  rw [smallPoly,ite_eq_left ho.1.1,starNode,ite_eq_left ho.1.1,div_mul_eq_mul_div]
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ y.lim _ _ _ y.col
  let b := y.b.eval (-4)
  let c := y.c.eval (-4)
  let e := y.e.eval (-4)
  have he : (1-a)*m*|c| ≤ |b*c-4*e^2| := by
    have ht := abs_sub_abs_le_abs_sub (b*c) (4*e^2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*e^2)] at ht
    have hs := mul_le_mul_of_nonneg_left (le_abs_self (b*c)) ha
    have hh : 4*e^2 ≤ a*(b*c) := h₂
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)) hp.le).trans
    change (1-a)*(|b| * |c|) ≤ _
    rw [← abs_mul]
    linarith
  apply (le_div_iff₀' (mul_pos hp hm)).mpr
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans h₁

theorem outsideNodes : OutsideNodes := by
  intro d hd hm
  obtain ⟨B,hB,h⟩ := smallPoly_sign hd hm
  obtain ⟨R,hR,hr⟩ := (em (equalOdd d)).elim (exceptional_small hd) (regular_small hd hm)
  refine ⟨max B (B*R),by positivity,?_⟩
  intro γ z hz b c e hc
  let y : Family d := ⟨γ,z,b,c,e,hz,hc⟩
  constructor
  · exact (h y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  apply (mul_le_mul_of_nonneg_left (h y) (abs_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (hr y) hB.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (normV_nonneg _)

end Move
end CriticalFeedback.Dilation
