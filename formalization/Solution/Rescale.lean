module

public import Solution.ScaleDeletion

/-! # Normalizing the two nonzero evaluations on actual samples -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {γ q : ℝ} {d : Size} {x : Sample s} {v : Values s}
  {w : ℕ → Values s} {a : FirstData (layout d)}

@[expose] def normalizeValues (v : Values s) : Values s :=
  ⟨v.U,changeRows v.α⁻¹ v.β⁻¹ v.rows,1,1⟩

@[expose] def normalizeSample (x : Sample s) : Sample s :=
  Dilation.rescale x x.α⁻¹ x.β⁻¹ 1 1

theorem limits.normalized (h : limits s w v) (ha : v.α ≠ 0) (hb : v.β ≠ 0) :
    limits s (fun i => normalizeValues (w i)) (normalizeValues v) := by
  obtain ⟨hu,⟨hA,hB,hC,hD⟩,hα,hβ⟩ := h
  exact ⟨hu,⟨hA.scaled (hα.inv₀ ha),hB.scaled (hα.inv₀ ha),
    hC.scaled (hβ.inv₀ hb),hD.scaled (hβ.inv₀ hb)⟩,tendsto_const_nhds,tendsto_const_nhds⟩

theorem normalize_sample (hx : sampleAt s q x) (hp : prepared s q true x)
    (hs : s.valid) (hq : validQ q) :
    let y := normalizeSample x
    sampleAt s q y ∧ prepared s q false y ∧ y.J = x.J ∧ y.W = x.W ∧
      valuesAt s q y = normalizeValues (valuesAt s q x) ∧ MJ s q y = MJ s q x ∧
      MW s q y = MW s q x := by
  have ha := hx.2.2.1
  have hb := hx.2.2.2.1
  have hu := hx.rescaledU (inv_ne_zero ha) (inv_ne_zero hb) 1 1
  refine ⟨hx.rescale (inv_ne_zero ha) (inv_ne_zero hb) one_ne_zero one_ne_zero,
    ⟨?_,?_⟩,?_,?_,?_,hx.rescaledForms hs hq (inv_ne_zero ha) (inv_ne_zero hb)⟩
  · rw [normalizeSample,hu];exact hp.1
  · simp [normalizeSample,Dilation.rescale,inv_mul_cancel₀ ha,inv_mul_cancel₀ hb]
  · simp [normalizeSample,Dilation.rescale]
  · simp [normalizeSample,Dilation.rescale]
  simp only [valuesAt,normalizeValues,normalizeSample,hu,rowTable_scale]
  simp [Dilation.rescale,inv_mul_cancel₀ ha,inv_mul_cancel₀ hb]

@[expose] def normalizeFirst (a : FirstData s) : FirstData s := ⟨normalizeValues a.v,a.MJ,a.MW⟩

theorem first.normalized (h : first d γ q true a) (hs : (layout d).valid)
    (ha : a.v.α ≠ 0) (hb : a.v.β ≠ 0) : first d γ q false (normalizeFirst a) := by
  obtain ⟨hq,x,⟨hx,hj,hw⟩,hp,hv,hJ,hW⟩ := h
  have he := fun i => normalize_sample (hx i) (hp i) hs hq
  refine ⟨hq,fun i => normalizeSample (x i),⟨fun i => (he i).1,?_,?_⟩,fun i => (he i).2.1,
    ?_,hJ.congr (fun i => (he i).2.2.2.2.2.1.symm),hW.congr (fun i => (he i).2.2.2.2.2.2.symm)⟩
  · exact hj.congr (Eventually.of_forall fun i => (he i).2.2.1.symm)
  · exact hw.congr (Eventually.of_forall fun i => (he i).2.2.2.1.symm)
  have ht : (fun i => valuesAt (layout d) q (normalizeSample (x i))) =
      fun i => normalizeValues (valuesAt (layout d) q (x i)) :=
    funext fun i => (he i).2.2.2.2.1
  rw [ht]
  exact hv.normalized ha hb

@[expose] def normalizeSecond (z : SecondData s) : SecondData s :=
  ⟨normalizeValues z.v,z.J₀,z.W₀,z.J₁,z.W₁⟩

theorem rescale : Rescale := by
  intro d hd hm γ z hz
  obtain ⟨ha,_,_,hb⟩ := survivingScales d hd hm _ _ hz
  refine ⟨normalizeSecond z,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨q,a,h⟩ := hz
  have hv := h.2.2.1
  obtain ⟨φ,hφ,he⟩ := eventually_strict ((hv.2.2.1.eventually_ne ha).and
    (hv.2.2.2.eventually_ne hb))
  obtain ⟨hq,hf,hl,hj,hw,hJ,hW⟩ := h.subseq hφ
  exact ⟨q ∘ φ,fun i => normalizeFirst (a (φ i)),hq,
    fun i => (hf i).normalized (valid hd hm) (he i).1 (he i).2,
    hl.normalized ha hb,hj,hw,hJ,hW⟩

end CriticalFeedback.Dilation.Move
