module

public import Solution.LastInduction

/-! # Exclusion of the last limit and boundedness of all bad displacements -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move

theorem noLastLimit : NoLastLimit := by
  intro d hd hm
  rintro ⟨z,hz⟩
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨b,r,hr⟩ := (lastNode d hd hm z hz _ hw).2
  have ht := (twoMomentsProof d hd hm z hz _ _ _ hw hr).2
  have he := (infinityCoefficient d hd hm z hz _ _ _ hw hr).2.2
  obtain ⟨hO,hE,hB⟩ := signSums d hd hm _ _ _ hw ht he (fun i => (hr i).2.2.2)
  obtain ⟨_,_,_,_,_,_,_,hs,_,hn,hg,_⟩ := lastValues d hd hm z hz
  have hne : r ≠ 0 := by
    intro h
    apply hn
    funext j
    apply ((hg j).mono (by unfold zGrade;split <;> omega : zGrade d ≤ (ell d:ℤ)-1)).eval_zero hw.1
    intro i
    have hi := (hr i).2.1
    rw [h,Pi.zero_apply,zero_smul] at hi
    exact congrFun hi j
  rcases moving_cases hm with ho|h₀
  · exact hne (hO ho).2
  rcases Nat.even_or_odd (layout d).h with hh|hh
  · exact hne (hE h₀ hh).2
  have hb := ((lastInduction d hd hm h₀ hh _ hz _ hw).2 _ _ hr (hB h₀ hh).2).2.2
  rw [LastData.Bstar,hb,deriv_zero_row,applyV_zero] at hs
  exact (node_degrees hd hm).1.ne_zero hs.symm

theorem displacementBound : DisplacementBound := by
  intro d hd hm
  by_contra! hn
  choose γ hγ hg using fun k : ℕ => hn _ (Nat.cast_add_one_pos k)
  have ht : Tendsto (fun k => |γ k|) atTop atTop :=
    tendsto_atTop_mono (fun k => (le_add_of_nonneg_right zero_le_one).trans (hg k).le)
      tendsto_natCast_atTop_atTop
  have he (k : ℕ) : ∃ y, second d (γ k) false y := by
    obtain ⟨z,hz⟩ := secondLimits d hd hm _ (hγ k)
    obtain ⟨y,hy,_⟩ := rescale d hd hm _ _ hz
    exact ⟨y,hy⟩
  choose y hy using he
  obtain ⟨φ,z,_,h⟩ := lastExtraction d hd hm _ _ ht hy
  exact noLastLimit d hd hm ⟨z,_,_,h⟩

end CriticalFeedback.Dilation.Move
