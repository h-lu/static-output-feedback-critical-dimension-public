module

public import Solution.LastNode

/-! # The first two moments and the extra coefficient at infinity -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w b r : Fin (ell d) → ℝ} {z : LastData (layout d)}

theorem nodes.sum_residue (hw : nodes d w) (hd : d.valid) (hm : d.moving)
    {f : RPoly} (hf : grade ((ell d:ℤ)-2) f) : ∑ i, residue d f (w i) = 0 := by
  have hn := ell_ge hd
  have he : f.natDegree < ell d := by
    rcases hf with rfl|hf
    · rw [natDegree_zero];omega
    omega
  exact (nodal_sum (node_degrees hd hm).1 (node_degrees hd hm).2.1 hw.1 hw.2 he).trans
    (hf.coeff_zero (by omega))

theorem residueMoments : ResidueMoments := by
  intro d hd hm w hw f hf
  refine ⟨hw.sum_residue hd hm hf,fun hg => ?_⟩
  have hx : grade 1 (X : RPoly) := .inr (by simp)
  have ht := hw.sum_residue hd hm ((hx.mul hg).mono (by omega))
  simpa only [residue,eval_mul,eval_X,mul_div_assoc] using ht

theorem ratios.product (h : ratios d z w b r) (i : Fin (ell d)) :
    residue d (applyV z.Z z.Bnext) (w i) = b i * r i := by
  rw [(h i).2.2.1,residue,residue,apply_atNode_scale (h i).2.1,mul_div_assoc,mul_comm]

theorem twoMomentsProof : TwoMoments := by
  intro d hd hm z hz w b r hw h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hg,_⟩ := lastValues d hd hm _ hz
  obtain ⟨h₁,h₂⟩ := residueMoments d hd hm _ hw _ (hg.mono (by omega))
  specialize h₂ hg
  simp only [h.product,← mul_assoc] at h₁ h₂
  exact ⟨h.product,h₁,h₂⟩

theorem lastLimit.infinity_grade (h : lastLimit d z) (hd : d.valid) (hm : d.moving)
    (ho : Odd (layout d).h) : grade ((ell d:ℤ)-2) (applyV z.R z.Bnext) := by
  obtain ⟨_,hr,_,hb,hk,_⟩ := lastValues d hd hm _ h
  obtain ⟨hx,_,_,_,hy,_⟩ := gradeTable d hd hm
  have he := hy ho
  exact (hr.saving hb (j := nB (layout d)+1) (fun i hi => hk i (by omega))).mono (by omega)

theorem infinityCoefficient : InfinityCoefficient := by
  intro d hd hm z hz w b r hw h
  obtain ⟨_,_,_,_,_,he,_,_,_,_,_,_,ha,hb⟩ := lastValues d hd hm _ hz
  have ht (i) : residue d (applyV z.Z (Y₀ d z)) (w i) = pVal d (w i) * r i := by
    rw [residue,apply_atNode_scale (h i).2.1,he,pVal,mul_div_assoc,mul_comm]
  refine ⟨ht,fun _ => hz.infinity_grade hd hm,?_,?_⟩
  · intro ho
    have hg : grade ((ell d:ℤ)-2) (applyV z.Z (Y₀ d z)) := by
      rcases moving_cases hm with ht|ht
      · exact (ha ht).mono (by omega)
      have hu := ho.resolve_left (fun hn => zero_ne_one (ht.symm.trans hn.1))
      have hy := (gradeTable d hd hm).2.2.2.1 hu
      exact (hb ht).mono (by omega)
    simpa only [ht] using hw.sum_residue hd hm hg
  rintro ⟨_,ho⟩
  exact (sum_congr rfl (fun i _ => (h i).2.2.1)).trans
    (hw.sum_residue hd hm (hz.infinity_grade hd hm ho))

end CriticalFeedback.Dilation.Move
