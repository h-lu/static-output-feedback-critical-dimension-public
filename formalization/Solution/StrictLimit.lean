module

public import Solution.PairSign

/-! # The strict cofactor limit, with no transversality requirement on a chart -/

public section
noncomputable section
open Matrix Polynomial Filter
namespace CriticalFeedback.Dilation

variable {s : ℕ}

theorem paired_det_ne {Y : TwinFrame s} (hy : Frame Y)
    (hd : Disjoint (spanCols Y) (spanCols (rotate Y))) :
    (beside Y (rotate Y)).det ≠ 0 := by
  intro he
  obtain ⟨w,hw,h⟩ := exists_mulVec_eq_zero_iff.mpr he
  let u := w ∘ Fin.castAdd s
  let v := -(w ∘ Fin.natAdd s)
  have hv : Y *ᵥ u = rotate Y *ᵥ v := by
    rw [show v = -(w ∘ Fin.natAdd s) from rfl,mulVec_neg]
    apply eq_neg_of_add_eq_zero_left
    funext i
    have h' := congrFun h i
    simp only [mulVec,dotProduct,Fin.sum_univ_add,beside_left,beside_right] at h'
    exact h'
  have hz := (Submodule.disjoint_def.mp hd) (x := Y *ᵥ u) ⟨u,rfl⟩ ⟨v,hv.symm⟩
  have hu : u = 0 := frame_iff_injective.mp hy (hz.trans (mulVec_zero _).symm)
  obtain ⟨ht,hb⟩ := rotated_block hv
  rw [hu,mulVec_zero,eq_neg_iff_add_eq_zero,zero_add] at ht
  rw [hu,mulVec_zero] at hb
  have hk : v = 0 := by
    apply frame_iff_injective.mp (hy.map flipHom)
    rw [mulVec_zero]
    funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i =>
      rw [finSumFinEquiv_apply_left]
      exact congrFun hb.symm i
    | inr i =>
      rw [finSumFinEquiv_apply_right]
      exact congrFun ht i
  apply hw
  funext i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    rw [finSumFinEquiv_apply_left]
    exact congrFun hu i
  | inr i =>
    rw [finSumFinEquiv_apply_right]
    exact neg_eq_zero.mp (congrFun hk i)

theorem strictLimit_exists : StrictLimit := by
  intro d l s hd hl hs q c G Ω Z h
  obtain ⟨hm,Y,hy,hr,_,ht⟩ := reflectedPlane d l s hd hl hs q c G Ω Z h
  choose F hk he using fun i => (cofactorGrades d l s hd hl hs (q i) (c i) (G i)
    (h.1.1 i) (h.2.1 i).1).2
  have hf : FracLim atTop (fun i => embed (F i)) (beside Y (rotate Y)).det :=
    (h.paired hr).congr (Eventually.of_forall fun i => (he i).symm)
  obtain ⟨B,hb,hu⟩ := hf.recover (Eventually.of_forall hk)
  obtain ⟨r,hz⟩ := mass_ne (hm.trans_ne one_ne_zero)
  refine ⟨B,⟨⟨F,he,hb⟩,embed_ne_zero.mp (hu.trans_ne (paired_det_ne hy ht)),
    paired_axis hs hz hr hu⟩,?_⟩
  intro V _ hv
  rw [hu]
  exact (h.paired hr).unique (h.paired hv)

end CriticalFeedback.Dilation
