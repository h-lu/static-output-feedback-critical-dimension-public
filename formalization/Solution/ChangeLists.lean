module

public import Solution.ComplementaryFrame
public import Solution.CenteredExclusion

/-! # The three simultaneous changes of presentation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {s : Lists} {q c : ℝ} {A B : RPoly}

theorem simultaneous.neg_second (h : simultaneous s q A B) : simultaneous s q A (-B) := by
  obtain ⟨x,hx,ha,hb⟩ := h
  refine ⟨fun i => rescale (x i) 1 1 1 (-1),fun i =>
    (hx i).rescale one_ne_zero one_ne_zero one_ne_zero (by norm_num),?_,?_⟩
  · simpa only [rescale,map_one,one_mul] using ha
  simpa only [rescale,map_neg,map_one,neg_one_mul] using hb.neg

namespace Move
variable {d : Size}

theorem change_N (hd : d.valid) (hn : d.typeN) (hq : validQ q) (h : adjacent d q c) :
    simultaneous (layout d) q (J d c) (W d c) := by
  obtain ⟨H,hh,α,β,hab,hj,hw⟩ := h
  choose Z hz hker hT h using fun i => complementaryFrame d q c (H i) hd hn hq (hh i)
  choose a b ha hb he hg using h
  have ht := CoeffTendsto.const (atTop : Filter ℕ) (X+C c)
  have h₁ := hj.substitute ht
  have h₂ := hw.substitute ht
  simp only [J,W,hn.1,zero_ne_one,ite_false]
  apply simultaneous.neg_second
  apply simultaneous_prefixes (valid hd (Or.inr (Or.inr hn))) rfl
    (fun i => complementary d q (Z i)) hT
    (u := fun i => reflect (d.L-1) ((C (α i)⁻¹ * Jdet d q c (H i)).comp (X+C c)))
    (v := fun i => reflect d.L ((C (β i)⁻¹ * Wdet d q c (H i)).comp (X+C c)))
  · intro j
    simp only [coeff_reflect];exact h₁ _
  · intro j
    simp only [coeff_reflect];exact h₂ _
  · intro i
    refine ⟨(α i)⁻¹/a i,div_ne_zero (inv_ne_zero (hab i).1) (ha i),?_⟩
    rw [he i,mul_comp,C_comp,reflect_C_mul,← mul_assoc,← map_mul,div_mul_cancel₀ _ (ha i)]
  intro i
  refine ⟨(β i)⁻¹/b i,div_ne_zero (inv_ne_zero (hab i).2) (hb i),?_⟩
  rw [hg i,mul_comp,C_comp,reflect_C_mul,← mul_assoc,← map_mul,div_mul_cancel₀ _ (hb i)]

theorem changeLists : ChangeLists := by
  intro d hd hm q c hq h
  rcases hm with ho|hm|hn
  · have he := ho.1
    simp only [J,W,he,ite_true,same_O hd ho]
    exact Centered.exchanged_pair hd he (by simpa [theta,he] using h)
  · have he := hm.1
    have hr : adjacent d q⁻¹ c := by simpa [theta,he,hm.2.2] using h
    have hh := (reverseLists _ _ (Centered.valid hd) hq.inv).2 _ _ (Centered.initial_pair hd hr)
    rw [inv_inv,Centered.j_grade hd,Centered.w_grade hd,Centered.top,he,add_zero] at hh
    simpa only [J,W,he,zero_ne_one,ite_false,same_M hm] using hh.neg_second
  exact change_N hd hn hq (by simpa [theta,not_le.mpr hn.2.2] using h)

end Move
end CriticalFeedback.Dilation
