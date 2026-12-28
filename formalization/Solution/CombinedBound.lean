module

public import Solution.CombinedLimit

/-! # Evaluation at the zero of the linear weight outside the nodes -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem insert_add_form (A B : Form n) (Y : Vec n) :
    insertV (A+B) Y = insertV A Y + insertV B Y := vecMul_add A B Y

theorem insert_sub_form (A B : Form n) (Y : Vec n) :
    insertV (A-B) Y = insertV A Y - insertV B Y := vecMul_sub A B Y

namespace Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)}

theorem κ_large (hd : d.valid) : 1 ≤ κ d := by
  have hl : (4:ℝ) ≤ d.L := by exact_mod_cast hd.L_four
  unfold κ
  split <;> linarith

theorem second.star_insert (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    |γ| * evalNorm (starNode d) z.v.S ≤
      evalNorm (starNode d) (insertV (combined d γ z) z.v.Astar) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hA,_⟩ := reducedForms d hd hm _ _ h
  have he := (nodeRule d hd hm).2.2.2.2.1
  have ht : evalNorm (starNode d) (insertV (combined d γ z) z.v.Astar) =
      evalNorm (starNode d) (scaleV (C (κ d*γ)) (scaleV (C (-2)) z.v.S)) := by
    rw [combined,insert_add_form,insert_scaleM,insert_scaleM,hA]
    simp only [evalNorm,Pi.add_apply,scaleV,eval_add,eval_mul,he,zero_mul,zero_add]
  rw [ht,evalNorm_scale,evalNorm_scale,eval_C,eval_C,abs_mul,abs_neg,
    abs_of_pos (show (0:ℝ) < 2 by norm_num),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (evalNorm_nonneg _ _)
  have hk := (κ_large hd).trans (le_abs_self _)
  nlinarith [abs_nonneg γ,mul_le_mul_of_nonneg_right hk (abs_nonneg γ)]

theorem combinedBound : CombinedBound := by
  intro d hd hm
  obtain ⟨B,hb,h⟩ := combined_bounds hd hm
  refine ⟨B,hb,?_⟩
  intro γ z hz
  obtain ⟨hj,hw⟩ := hz.JW_grade hd hm
  have hg := hz.interpolant_grade hd hm
  have ht := h _ _ hz
  have he := (le_add_of_nonneg_right (evalNorm_nonneg _ _)).trans ht
  have hv := (le_add_of_nonneg_left (normM_nonneg _)).trans ht
  refine ⟨hj,hw,?_,?_⟩
  · intro hn
    rw [interpolant_regular hm hn] at hg he hv
    exact ⟨hg,he,(hz.star_insert hd hm).trans hv⟩
  intro ho
  rw [interpolant_equal ho] at hg he
  exact ⟨hg,he⟩

end Move
end CriticalFeedback.Dilation

