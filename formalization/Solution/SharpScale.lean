module

public import Solution.FormScale

/-! # Upper and lower estimates with constants uniform over all second limits -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move

theorem sharpScale : SharpScale := by
  intro d hd hm
  obtain ⟨A,hA,ha⟩ := S_bound hd hm
  obtain ⟨B,hB,hb⟩ := B_bound hd hm
  obtain ⟨R,hR,hr⟩ := scale_form_bound hd hm
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  let s := layout d
  obtain ⟨K,hK,h⟩ := apply_bound s.n s.H' (2*nB s+yDef d) (nB s)
  have hE := coeffNorm_pos (node_degrees hd hm).1.ne_zero
  let b := max A (max (2*B) R)
  have hp : 0 < b := by unfold b; positivity
  have ha' : A ≤ b := le_max_left _ _
  have hb' : 2*B ≤ b := le_max_of_le_right (le_max_left _ _)
  have hr' : R ≤ b := le_max_of_le_right (le_max_right _ _)
  refine ⟨coeffNorm (E d)/(K*b),b,1,by positivity,hp,zero_lt_one,?_⟩
  intro γ z hg hz
  obtain ⟨c,e,f,hc⟩ := hz.columns hd hm
  let y : Family d := ⟨γ,z,c,e,f,hz,hc⟩
  have hs : |γ| * normV z.v.S ≤ b := (ha y).trans ha'
  have ht : normV z.v.rows.B ≤ b * |γ| := by
    apply (hb _ _ hz).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
    nlinarith
  have he := h _ _ (endpoints d hd hm _ _ _ hz).2.2.1 (hz.row_hyp hd hm hw (atB _)).gy
  change coeffNorm (applyV z.v.S z.v.Bstar) ≤ _ at he
  rw [(reducedForms d hd hm _ _ hz).2.2.2.2.2.2.2.1] at he
  obtain ⟨hj,hW⟩ := hr y
  refine ⟨⟨?_,hs⟩,⟨?_,ht⟩,hj.trans hr',hW.trans hr'⟩
  · rw [div_le_iff₀ (mul_pos hK hp)]
    exact (he.trans (mul_le_mul_of_nonneg_left ht
      (mul_nonneg hK.le (normV_nonneg _)))).trans_eq (by ring)
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hK hp)]
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg γ)).trans (by
    convert mul_le_mul_of_nonneg_right hs (mul_nonneg hK.le (normV_nonneg z.v.rows.B))
      using 1 <;> ring)

end CriticalFeedback.Dilation.Move
