module

public import Solution.PrefixSamples
public import Solution.RecenterProfiles

/-! # Putting the two normalized determinants in the centered ordering -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
open Move
variable {d : Size} {q c : ℝ} {n k l : ℕ}

theorem translated_exchange (h : k+l=n) (H : Generators n) (q c : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ (C z⁻¹ * prefixPoly l k q c H).comp (X+C c) =
      C a * prefixPoly k l q 0 (interchange (recenter H c)) := by
  obtain ⟨u,hu,he⟩ := prefix_exchange h (recenter H c) q
  refine ⟨z⁻¹/u,div_ne_zero (inv_ne_zero hz) hu,?_⟩
  rw [mul_comp,C_comp,he,← mul_assoc,← map_mul,div_mul_cancel₀ _ hu,
    prefix_recenter (by omega : l+k=n)]

namespace Centered

theorem initial_pair (hd : d.valid) (ha : adjacent d q c) :
    simultaneous (layout d) q ((P (d.L-1)).comp (X+C c)) ((P d.L).comp (X+C c)) := by
  obtain ⟨H,hh,α,β,hn,hj,hw⟩ := ha
  have hr := CoeffTendsto.const (atTop : Filter ℕ) (X+C c)
  have hl := (dimensions d hd).2.2.1
  apply simultaneous_prefixes (valid hd) (length hd).symm (fun i => recenter (H i) c)
    (fun i => (hh i).recenter c) (hj.substitute hr) (hw.substitute hr)
  · intro i
    refine ⟨(α i)⁻¹,inv_ne_zero (hn i).1,?_⟩
    simp only [Jdet,layout,mul_comp,C_comp,prefix_recenter (by omega : d.a+1+d.g=d.m)]
  · intro i
    refine ⟨(β i)⁻¹,inv_ne_zero (hn i).2,?_⟩
    simp only [Wdet,layout,mul_comp,C_comp,prefix_recenter (by omega : d.a+(d.g+1)=d.m)]

theorem exchanged_pair (hd : d.valid) (he : d.e = 1) (ha : adjacent d q c) :
    simultaneous (layout d) q ((P d.L).comp (X+C c)) ((P (d.L-1)).comp (X+C c)) := by
  obtain ⟨H,hh,α,β,hn,hj,hw⟩ := ha
  have hr := CoeffTendsto.const (atTop : Filter ℕ) (X+C c)
  have hl := (dimensions d hd).2.2.1
  have hg : d.g = d.a := by have := hd.g_eq;omega
  have hb : d.dG = d.D := by rw [hd.dG_eq,hg];rfl
  refine simultaneous_prefixes (valid hd) (length hd).symm
    (fun i => interchange (recenter (H i) c)) ?_ (hw.substitute hr) (hj.substitute hr) ?_ ?_
  · intro i
    simpa only [layout,hb] using ((hh i).recenter c).interchange
  · intro i
    simp only [layout,Wdet,hg]
    exact translated_exchange (by omega : d.a+1+d.a=d.m) _ _ _ (hn i).2
  · intro i
    simp only [layout,Jdet,hg]
    exact translated_exchange (by omega : d.a+(d.a+1)=d.m) _ _ _ (hn i).1

theorem centerLists : CenterLists := by
  intro d hd hc
  refine ⟨valid hd,odd_g hd hc,commonGrade hd,j_grade hd,w_grade hd,?_⟩
  intro q _ ha
  rcases hc with ⟨he,_⟩|⟨he,_⟩
  · simpa [he,top] using initial_pair hd ha
  · simpa [he,top,Nat.sub_add_cancel (show 1 ≤ d.L from by have := hd.a_lt_L;omega)]
      using exchanged_pair hd he ha

end Centered
end CriticalFeedback.Dilation
