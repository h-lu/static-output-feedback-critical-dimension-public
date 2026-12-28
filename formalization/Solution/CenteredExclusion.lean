module

public import Solution.CenterSquare

/-! # Exclusion of simultaneous adjacent lists with center zero -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {Z Y : Vec (layout d).n} {π : ℕ} {w : Fin (ell d) → ℝ}

theorem parity_zero (hd : d.valid) (hc : d.centered)
    (hu : gradeV (layout d).h Z) (hg : gradeV (layout d).dG Y) (hi : isometry Z)
    (hw : Function.Injective w) (hz : ∀ i, w i < -1/4 ∧ (E₀ d).eval (w i) = 0)
    (hk : kills (part 0 Z) (part 1 Z) (part π Y) (((layout d).g-1)/2+1))
    (he : ∀ j : ℕ, ((layout d).g-1)/2 ≤ j →
          let T := deriv (part π Y) j
          nodalMean (E₀ d) (V₀ d) w (test (variation (part 0 Z) (part 1 Z)) T (deriv T 1)) = 0) :
    part π Y = 0 := by
  apply coefficientTest _ _ _ hi
  intro j
  induction j with
  | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · subst i
      by_cases hj : j < ((layout d).g-1)/2+1
      · exact hk _ hj
      cases j with
      | zero => omega
      | succ j =>
        have ht : ((layout d).g-1)/2 ≤ j := by omega
        exact kills_step hd hc hu hg hw hz ht ih (he _ ht)
    exact ih _ h

theorem no_center_sequence (hd : d.valid) (hc : d.centered)
    {q : ℕ → ℝ} (ht : Tendsto q atTop (𝓝 (-1)))
    (h : ∀ i, validQ (q i) ∧ adjacent d (q i) 0) : False := by
  have hs := (centerLists d hd hc).2.2.2.2.2
  choose U G a hu using fun i => firstExtraction d hd hc _ (h i).1 (hs _ (h i).1 (h i).2)
  have he (i) := And.intro (h i).1 (hu i)
  have ha := vanishingEvaluation d hd hc q a U G ht he
  obtain ⟨_,Z,Y,_,hZ,hY,hi,hn,_,hk⟩ := centerTest d hd hc q a U G ht he ha
  obtain ⟨w,hw,hz⟩ := (centerNodes d hd hc).2.2.2.2
  have hp (π : ℕ) (hπ : π ≤ 1) : part π Y = 0 :=
    parity_zero hd hc hZ.grade hY.grade hi hw (fun i => ⟨(hz i).1,(hz i).2.1⟩)
      (hk π hπ).1 (fun j hj => (hk π hπ).2 j hj w hw (fun i => (hz i).2.1))
  have hy : Y = 0 := by
    funext j
    have h₀ : evenPart (Y j) = 0 := congrFun (hp 0 (by decide)) j
    have h₁ : oddPart (Y j) = 0 := congrFun (hp 1 le_rfl) j
    rw [parts_eq (Y j),h₀,h₁]
    simp
  exact one_ne_zero (hn.symm.trans (hy ▸ normV_zero))

theorem centeredExclusion : CenteredExclusion := by
  intro d hd hc
  have he : ∀ᶠ θ in 𝓝 (-1:ℝ), validQ θ → ¬ adjacent d θ 0 := by
    by_contra hh
    have hf := not_eventually.mp hh
    simp only [not_imp,not_not] at hf
    obtain ⟨q,hq,h⟩ := frequently_iff_seq_forall.mp hf
    exact no_center_sequence hd hc hq h
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun θ hθ ht => h (show θ ∈ Metric.ball (-1:ℝ) r by
    simpa [Metric.mem_ball,Real.dist_eq] using ht) hθ⟩

end CriticalFeedback.Dilation.Centered
