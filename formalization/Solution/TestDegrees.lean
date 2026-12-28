module

public import Solution.ParityTests

/-! # The eight signed degree bounds for testing on endpoint rows -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {q : ℕ → ℝ} {x : ℕ → Sample (layout d)}
  {u : Bool} {z : SecondData (layout d)} {n D k l π : ℕ} {j₀ w₀ : ℤ}

@[expose] def testCost (a D k π n : ℕ) : ℤ :=
  (a:ℤ)+2*D-(2*(k:ℤ)+1)-2*↑(2*n+π:ℕ)-2

theorem ActualForms.tested (h : ActualForms d u q x z) (hlam : lam d ≤ 1)
    {f y : ℕ → Vec (layout d).n} {Y : Vec (layout d).n}
    (hY : vlim D y Y) (hπ : π ≤ 1)
    (hr : ∀ i, costs (MJ (layout d) (q i) (x i)) (layout d).j₀ D k (f i) ∧
      costs (MW (layout d) (q i) (x i)) (layout d).w₀ D l (f i) ∧
      ∃ c : ℝ, y i = scaleV (C c) (part π (f i)))
    (hj : testCost (layout d).j₀ D k π n ≤ 2*(ell d:ℤ)+j₀)
    (hw : testCost (layout d).w₀ D l π n ≤ 2*(ell d:ℤ)+w₀) :
    Move.tested d z Y n j₀ w₀ := by
  intro j _
  let r := 2*(ell d:ℤ) - 4*((j:ℤ)-n)
  let T i := deriv (y i) j
  have hJ (i) : grade (r+j₀)
      (test (MJ (layout d) (q i) (x i)) (sqV (T i)) (sqV (deriv (T i) 1))) :=
    ((hr i).1.test_row hπ (hr i).2.2 j).mono (by unfold r;unfold testCost at hj;omega)
  have hW (i) : grade (r+w₀)
      (test (MW (layout d) (q i) (x i)) (sqV (T i)) (sqV (deriv (T i) 1))) :=
    ((hr i).2.1.test_row hπ (hr i).2.2 j).mono (by unfold r;unfold testCost at hw;omega)
  have ht := hY.deriv j
  exact ⟨limit_main_test (by decide) h.mainJ ht hJ,
    limit_test (by decide : 1 ≤ 1) h.smallJ ht (fun i => ⟨_,rfl⟩) hJ,
    limit_main_test hlam h.mainW ht hW,
    limit_test (by omega : 1-lam d ≤ 1) h.smallW ht (fun i => ⟨_,rfl⟩) hW⟩

theorem testDegrees : TestDegrees := by
  intro d hd hm γ u z hz
  obtain ⟨q,x,h⟩ := hz.forms hd hm
  have hs := valid hd hm
  obtain ⟨hA,hB,hC,hD⟩ := h.values.2.1
  have hc := fun i => insertionCosts _ _ _ hs (h.valid i) (h.sample i)
  have hr := fun i => row_selections hs (q i) (x i)
  obtain ⟨_,_,_,_,_,hf,hg,_,hj,hw,_⟩ := gradeTable d hd hm
  have hlam : lam d ≤ 1 := by rw [lam_eq hd hm];exact hd.2.2.1
  have hp := hs.1
  have ht := hs.2.1
  unfold Lists.ΔF at hf
  unfold Lists.ΔG at hg
  dsimp only
  refine ⟨h.tested hlam (f := fun i => (x i).rows.F) (k := (layout d).f-1) (l := (layout d).f)
      hA (π := (layout d).f%2) (by omega) ?_ ?_ ?_,
    h.tested hlam (f := fun i => (x i).rows.F) (k := (layout d).f-1) (l := (layout d).f)
      hB (π := ((layout d).f-1)%2) (by omega) ?_ ?_ ?_,
    h.tested hlam (f := fun i => (x i).rows.G) (k := (layout d).g) (l := (layout d).g-1)
      hC (π := (layout d).g%2) (by omega) ?_ ?_ ?_,
    h.tested hlam (f := fun i => (x i).rows.G) (k := (layout d).g) (l := (layout d).g-1)
      hD (π := ((layout d).g+1)%2) (by omega) ?_ ?_ ?_⟩
  all_goals try simp only [testCost,nA,nB,nC,nD];omega
  all_goals
    intro i
    obtain ⟨a,b,c,e,ha,hb,hc',he⟩ := hr i
  · exact ⟨(hc i).1,(hc i).2.2.1,_,ha⟩
  · exact ⟨(hc i).1,(hc i).2.2.1,_,hb⟩
  · exact ⟨(hc i).2.1,(hc i).2.2.2,_,hc'⟩
  exact ⟨(hc i).2.1,(hc i).2.2.2,_,he⟩

end CriticalFeedback.Dilation.Move
