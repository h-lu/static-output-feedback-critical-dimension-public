module

public import Solution.DualColumns

/-! # One complementary frame for the two adjacent prefixes of type N -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {d : Size}

theorem length_sum (hd : d.valid) (hn : d.typeN) :
    d.m+(layout d).n = d.D+1+(d.dG+1) := by
  rw [length_N hn]
  exact (dimensions d hd).2.1.symm

theorem complementaryFrame : ComplementaryFrame := by
  intro d q c H hd hn hq hh
  let s := layout d
  have hw := hh.recenter c
  obtain ⟨Z,hz,he,ha⟩ := real_complement (length_sum hd hn) hw.2.2
  have h₀ := hn.1
  have hl := (dimensions d hd).2.2.1
  have hg : d.g+1 = d.a := by have := hd.g_eq;omega
  have hdg : d.dG = d.D-1 := by rw [Size.dG,h₀,add_zero]
  have hgn := hd.dG_eq
  have hD : d.D = d.a+d.b := rfl
  have hf : s.f = d.b := by rw [show s = _ from layout_N hn]
  have hs : s.g = d.b := by rw [show s = _ from layout_N hn]
  have hsF : s.dF = d.dG := by rw [show s = _ from layout_N hn,hdg]
  have hsG : s.dG = d.D := by rw [show s = _ from layout_N hn]
  have hp : s.n = d.b+d.b+1 := by rw [Lists.n,hf,hs]
  have he₁ : d.dG+1-d.g = s.f+1 := by omega
  have he₂ : d.D+1-(d.a+1) = s.g := by omega
  have he₃ : d.dG+1-(d.g+1) = s.f := by omega
  have he₄ : d.D+1-d.a = s.g+1 := by omega
  have hL : d.L = 2*d.a*d.b+d.a := by rw [hd.L_eq,h₀,zero_mul,add_zero]
  have hr₁ : (d.a+1)*(d.D+1-(d.a+1)) + d.g*(d.dG+1-d.g) = d.L-1 := by
    rw [he₁,he₂,hf,hs]
    have h : (d.a+1)*d.b+d.g*(d.b+1)+1 = d.L := by
      rw [hL]
      nlinarith [congrArg (· * d.b) hg]
    omega
  have hr₂ : d.a*(d.D+1-d.a) + (d.g+1)*(d.dG+1-(d.g+1)) = d.L := by
    rw [he₃,he₄,hf,hs,hg,hL];ring
  obtain ⟨hj,hv⟩ := old_grades hd hn hw q
  obtain ⟨α,hα,hj'⟩ := complement_prefix (by omega : d.a+1+d.g=d.m)
    (by omega : d.dG+1-d.g+(d.D+1-(d.a+1))=s.n) (by omega) (by omega) hq hw hz ha hr₁ hj
  obtain ⟨β,hβ,hv'⟩ := complement_prefix (by omega : d.a+(d.g+1)=d.m)
    (by omega : d.dG+1-(d.g+1)+(d.D+1-d.a)=s.n) (by omega) (by omega) hq hw hz ha hr₂ hv
  rw [he₁,he₂,prefix_recenter (by omega : d.a+1+d.g=d.m)] at hj'
  rw [he₃,he₄,prefix_recenter (by omega : d.a+(d.g+1)=d.m)] at hv'
  refine ⟨Z,hz,he,?_,α,β,hα,hβ,hj',hv'⟩
  change paired s.dF s.dG _
  rw [hsF,hsG]
  exact weighted_frame hz hq

end CriticalFeedback.Dilation.Move
