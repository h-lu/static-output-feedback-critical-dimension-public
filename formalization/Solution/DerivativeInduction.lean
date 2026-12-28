module

public import Solution.KilledTests

/-! # Recovery from annihilation through the endpoint -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {k j : ℕ} {γ : ℝ} {u : Bool}
  {z : SecondData (layout d)} {Y : Vec (layout d).n}

theorem deficit_bounds (hd : d.valid) (hm : d.moving) :
    xDef d ≤ yDef d ∧ yDef d ≤ xDef d+1 := by
  obtain ⟨_,_,_,he,ho,_⟩ := gradeTable d hd hm
  rcases Nat.even_or_odd (layout d).h with h|h
  · rw [he h];omega
  rw [ho h];omega

theorem second.row_bound (hz : second d γ u z) (hd : d.valid) (hm : d.moving)
    (hy : atRow z.v Y k) : gradeV (2*(k:ℤ)+yDef d) Y := by
  obtain ⟨_,_,_,⟨ha,hb,hc,he⟩,_⟩ := endpoints d hd hm _ _ _ hz
  have := deficit_bounds hd hm
  rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha.mono (by omega)
  · exact hb
  · exact hc.mono (by omega)
  exact he.mono (by omega)

theorem second.next_grades (hz : second d γ u z) (hd : d.valid) (hm : d.moving)
    (hy : atRow z.v Y k) (hj : k ≤ j) (hk : kills z.v.R z.v.S Y (j+1)) :
    grade ((ell d:ℤ)-1) (applyV z.v.R (deriv Y (j+1))) ∧
    grade ((ell d:ℤ)-1) (applyV z.v.S (deriv Y (j+1))) := by
  obtain ⟨_,hr,hs,_⟩ := endpoints d hd hm _ _ _ hz
  have hg := hz.row_bound hd hm hy
  obtain ⟨h₁,h₂,_⟩ := gradeTable d hd hm
  have := deficit_bounds hd hm
  exact ⟨(hr.saving (j := j+1) hg (fun i hi => (hk i hi).1)).mono (by omega),
    (hs.saving (j := j+1) hg (fun i hi => (hk i hi).2)).mono (by omega)⟩

theorem second.kills_step (hz : second d γ u z) (hd : d.valid) (hm : d.moving)
    (hy : atRow z.v Y k) (hj : k ≤ j) (hk : kills z.v.R z.v.S Y (j+1)) :
    kills z.v.R z.v.S Y (j+2) := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  have he := (hz.test_zero hd hm hy hj hk).2.2 w hw
  rw [← deriv_succ] at he
  obtain ⟨hr,hs⟩ := hz.next_grades hd hm hy hj hk
  exact hk.next (hw.square_zero hd hm hr hs he)

theorem second.killed (hz : second d γ u z) (hd : d.valid) (hm : d.moving)
    (hy : atRow z.v Y k) (hk : kills z.v.R z.v.S Y (k+1)) : Y = 0 := by
  have he (j : ℕ) (hj : k ≤ j) : kills z.v.R z.v.S Y (j+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact hk
    | succ j hj ih => exact hz.kills_step hd hm hy hj ih
  apply coefficientTest _ _ _ (endpoints d hd hm _ _ _ hz).1
  intro j i hi
  exact he (max k j) (le_max_left _ _) i (by omega)

theorem derivativeInduction : DerivativeInduction := by
  intro d hd hm γ u z hz
  dsimp only
  intro Y k hy
  refine ⟨?_,hz.killed hd hm hy⟩
  intro j hj hk
  obtain ⟨hj₀,hw₀,h⟩ := hz.test_zero hd hm hy hj hk
  exact ⟨hj₀,hw₀,h,hz.kills_step hd hm hy hj hk⟩

end CriticalFeedback.Dilation.Move
