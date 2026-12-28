module

public import Solution.FormEscape

/-! # The full divided deleted form stays bounded along the fixed-displacement sequence -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {q c : ℕ → ℝ} {x : ℕ → Sample (layout d)}
  {a : ℕ → FirstData (layout d)} {z : SecondData (layout d)} {T : Form (layout d).n}

theorem along.zero_scaled (h : along d γ false q a z) (hd : d.valid) (hm : d.moving)
    (hc : Tendsto c atTop (𝓝 0))
    (ht : mlim (layout d).w₀ (fun i => scaleM (C (c i)) (dividedMW (q i) (a i))) T) :
    T = 0 := by
  have hs := valid hd hm
  have hα := (second.unitScalars (d := d) (γ := γ) (z := z) ⟨q,a,h⟩).1
  obtain ⟨e,x,he,hx⟩ := select_samples h.2.1
  have hf := h.actual hd hm he hx
  have hu := hf.values.1
  have hM := h.transferMW hd hm he hx hc ht
  have hi := hM.wedge (hu.dilate hf.tends) (fun i =>
    (((deletionIdentity _ _ _ hs (hf.valid i) (hf.sample i)).2.2.1).scale _).scale _)
  have hp := h.2.2.2.2.2.2.scaled hc
  rw [map_zero,scaleM_zero] at hp
  have hw := hi.reflect_of_part (lam_cases hd hm)
    ((ht.part _).unique hp (fun i => by rw [dividedMW,mpart_scale,mpart_scale]))
  obtain ⟨Y,hY,_⟩ := hf.inputs.plusF hs
  have hy := fun i => (shiftedSymbol d hd hm).2.2.2 _ _ (hf.valid i) (hf.sample i)
  have hz := (hM.insert hY).zero (fun i => by
    rw [sampleMW,insert_scaleM,insert_scaleM,(hy i).1,scaleV_zero_vec,scaleV_zero_vec])
  have hj := (hu.apply hY).coeffs.unique
    (evaluated_limit hf.values.2.2.1 (layout d).f hf.targetJ.coeffs)
    (Eventually.of_forall fun i => (hy i).2)
  rw [hα,map_one,one_mul] at hj
  exact hw.of_insert hz (hj ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) (targets hd hm 0).2.2.1)

theorem fullDivided : FullDivided := by
  intro d hd hm γ q a z h
  have hg (i) : gradeM (layout d).w₀ (dividedMW (q i) (a i)) := (h.2.1 i).grades.2.2.scale _
  have hb : ∃ B : ℝ, 0 < B ∧ ∀ i, normM (dividedMW (q i) (a i)) ≤ B := by
    by_contra hn
    obtain ⟨φ,c,A,hφ,hc,ha,he⟩ := escape_form hg hn
    rw [(h.subseq hφ).zero_scaled hd hm hc ha,normM_zero] at he
    exact zero_ne_one he
  refine ⟨hb,?_⟩
  obtain ⟨B,_,ht⟩ := hb
  obtain ⟨ψ,T,hψ,hT⟩ := compact_form hg ht
  exact ⟨ψ,T,hψ,hT,_,_,h.subseq hψ,hT⟩

theorem second.full (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    ∃ T, fullLimit d γ z T := by
  obtain ⟨q,a,ha⟩ := h
  obtain ⟨_,T,_,_,hT⟩ := (fullDivided d hd hm _ _ _ _ ha).2
  exact ⟨T,hT⟩

theorem fullLimit.second (h : fullLimit d γ z T) : Move.second d γ false z := by
  obtain ⟨q,a,ha,_⟩ := h
  exact ⟨_,_,ha⟩

theorem fullLimit.part (h : fullLimit d γ z T) : mpart (1-lam d) T = z.W₁ := by
  obtain ⟨q,a,ha,hM⟩ := h
  exact (hM.part _).unique ha.2.2.2.2.2.2 (fun i => by rw [dividedMW,mpart_scale])

theorem fullLimit.actual (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    ∃ q x, Actual d false q x z.v ∧
      mlim (layout d).w₀ (fun i => sampleMW (layout d) (q i) (x i)) T := by
  obtain ⟨q,a,ha,hM⟩ := h
  obtain ⟨e,x,he,hx⟩ := select_samples ha.2.1
  exact ⟨q,x,ha.actual hd hm he hx,form_transfer he (fun i => (hx i).fullW) hM
    (fun i => ((hx i).sample.form_grades (valid hd hm) (ha.2.1 i).valid).2.scale _)⟩

end CriticalFeedback.Dilation.Move
