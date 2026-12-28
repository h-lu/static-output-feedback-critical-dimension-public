module

public import Solution.NodeEquation

/-! # Nonvanishing of the surviving covector and the two formulas for the nodal ratios -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ} {z : LastData (layout d)}
  {n : ℕ} {Y Z : Vec n} {t r : ℝ}

theorem apply_atNode (Y Z : Vec n) (t : ℝ) :
    (applyV Y Z).eval t = ∑ i, atNode Y t i * atNode Z t i := by
  simp only [applyV,eval_finsetSum,eval_mul,atNode]

theorem apply_atNode_scale {R : Vec n} (h : atNode Z t = r • atNode R t) (Y : Vec n) :
    (applyV Z Y).eval t = r * (applyV R Y).eval t := by
  rw [apply_atNode,apply_atNode,h,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem nodes.ratio_formula (hw : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d))
    {P : RPoly} (he : P.eval (w i) =
      w i ^ lam d * (Q d).eval (w i) * r + 2 * (K d).eval (w i)) :
    residue d P (w i) = if d.e = 1 then 4 + w i * pVal d (w i) * r
      else -4*w i + pVal d (w i) * r := by
  have hn := hw.deriv hd hm i
  rw [residue,he,lam_eq hd hm,K,pVal]
  rcases moving_cases hm with ho|he
  · rw [ite_eq_left ho.1,ite_eq_left ho.1,ho.1,pow_one,eval_mul,eval_ofNat]
    field_simp
    ring
  have h₀ : d.e ≠ 1 := by omega
  rw [ite_eq_right h₀,ite_eq_right h₀,he,pow_zero,eval_sub,eval_mul,hw.2,mul_zero,eval_mul,
    eval_mul,eval_ofNat,eval_X]
  field_simp
  ring

theorem lastNode : LastNode := by
  intro d hd hm z hz w hw
  obtain ⟨γ,a,h⟩ := hz
  have he := h.node_equation hd hm hw
  let F := applyV z.R z.Bnext
  let c (i) := w i ^ lam d * (Q d).eval (w i)
  let r (i) := (F.eval (w i) - 2*(K d).eval (w i)) / c i
  refine ⟨he,fun i => residue d F (w i),r,?_⟩
  intro i
  have ht : c i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hw.negative hd hm i).ne) (hw.Q_ne hd hm i)
  have hr : F.eval (w i) = c i * r i + 2*(K d).eval (w i) := by
    rw [show c i * r i = _ from mul_div_cancel₀ _ ht,sub_add_cancel]
  refine ⟨?_,?_,rfl,hw.ratio_formula hd hm i hr⟩
  · intro hn
    apply hw.Q_ne hd hm i
    rw [← h.end_eq hd hm,apply_atNode,hn]
    simp
  funext j
  have hl := congrFun (he i) j
  change F.eval (w i) * atNode z.R (w i) j =
    c i * atNode z.Z (w i) j + 2*(K d).eval (w i) * atNode z.R (w i) j at hl
  rw [hr] at hl
  change atNode z.Z (w i) j = r i * atNode z.R (w i) j
  apply mul_left_cancel₀ ht
  linear_combination -hl

end CriticalFeedback.Dilation.Move
