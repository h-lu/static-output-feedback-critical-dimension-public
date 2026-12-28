module

public import Solution.EndpointValues

/-! # Parity indices and degree bounds for the four rows -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {n a : ℕ} {Y : Vec n}

theorem gradeV.sharpPart (h : gradeV a Y) (π : ℕ) (hπ : π ≤ 1) :
    gradeV (↑((a-π)/2:ℕ)) (Dilation.part π Y) := by
  apply gradeV_nat.mpr
  intro i
  have := gradeV_nat.mp h i
  interval_cases π
  · exact (evenPart_degree _).trans (by omega)
  exact (oddPart_degree _).trans (by omega)

theorem gradeV.mono {r b : ℤ} (h : gradeV r Y) (he : r ≤ b) : gradeV b Y :=
  fun i => (h i).mono he

theorem vlim.graded {y : ℕ → Vec n} {b : ℤ} (h : vlim a y Y)
    (hg : ∀ i, gradeV b (y i)) : gradeV b Y :=
  fun i => grade.limit (h i).coeffs (Eventually.of_forall fun k => hg k i)

namespace Move
variable {s : Lists} {d : Size}

theorem row_selections (hs : s.valid) (q : ℝ) (x : Sample s) :
    let T := rowTable s q x
    ∃ a b c e : ℝ,
      T.A = scaleV (C a) (part (s.f%2) x.rows.F) ∧
      T.B = scaleV (C b) (part ((s.f-1)%2) x.rows.F) ∧
      T.C = scaleV (C c) (part (s.g%2) x.rows.G) ∧
      T.D = scaleV (C e) (part ((s.g+1)%2) x.rows.G) := by
  have := hs.1
  have hF : (s.f-1)%2 = 1-s.f%2 := by omega
  have hG : (s.g+1)%2 = 1-s.g%2 := by omega
  rw [hF,hG]
  rcases Nat.mod_two_eq_zero_or_one s.f with hf|hf <;>
    rcases Nat.mod_two_eq_zero_or_one s.g with hg|hg <;>
    simp only [rowTable,hf,hg,ite_true,one_ne_zero,ite_false,Xe,Xo,Ze,Zo,scaleV_mul,← map_mul] <;>
    exact ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩

theorem row_arithmetic (hd : d.valid) (hm : d.moving) :
    let s := layout d
    (↑((s.dF-s.f%2)/2:ℕ):ℤ) ≤ 2*(nA s:ℤ)+xDef d ∧
    (↑((s.dF-(s.f-1)%2)/2:ℕ):ℤ) ≤ 2*(nB s:ℤ)+yDef d ∧
    (↑((s.dG-s.g%2)/2:ℕ):ℤ) ≤ 2*(nC s:ℤ)+xDef d ∧
    (↑((s.dG-(s.g+1)%2)/2:ℕ):ℤ) ≤ 2*(nD s:ℤ)+yDef d-1-lam d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hO,hM,hN⟩ := gradeTable d hd hm
  have ha := hd.1
  have hb := hd.2.1
  rw [lam_eq hd hm]
  rcases hm with ho|hm|hn
  · obtain ⟨hx,hy⟩ := hO ho
    rw [layout_O ho,ho.1,hx,hy]
    dsimp [Size.D,nA,nB,nC,nD]
    have := ho.2.2.2
    have := ho.2.2.1
    omega
  · obtain ⟨hx,hy⟩ := hM hm
    rw [layout_M hm,hm.1,hx,hy]
    dsimp [Size.D,nA,nB,nC,nD]
    have := Nat.odd_iff.mp hm.2.1
    have := hm.2.2
    omega
  obtain ⟨hx,hy⟩ := hN hn
  rw [layout_N hn,hn.1,hx,hy]
  dsimp [Size.D,nA,nB,nC,nD]
  have := Nat.odd_iff.mp hn.2.1
  have := hn.2.2
  omega

theorem sample_rowGrades (hd : d.valid) (hm : d.moving)
    {q : ℝ} {x : Sample (layout d)} (hx : sampleAt (layout d) q x) :
    rowGrades d (rowTable (layout d) q x) := by
  obtain ⟨a,b,c,e,hA,hB,hC,hD⟩ := row_selections (valid hd hm) q x
  obtain ⟨ha,hb,hc,he⟩ := row_arithmetic hd hm
  unfold rowGrades
  dsimp only
  rw [hA,hB,hC,hD]
  exact ⟨((gradeV.sharpPart hx.1.1 _ (by omega)).mono ha).scale _,
    ((gradeV.sharpPart hx.1.1 _ (by omega)).mono hb).scale _,
    ((gradeV.sharpPart hx.1.2.1 _ (by omega)).mono hc).scale _,
    ((gradeV.sharpPart hx.1.2.1 _ (by omega)).mono he).scale _⟩

theorem Actual.rowGrades {u : Bool} {q : ℕ → ℝ} {x : ℕ → Sample (layout d)}
    {v : Values (layout d)} (h : Actual d u q x v) (hd : d.valid) (hm : d.moving) :
    Move.rowGrades d v.rows := by
  have hg := fun i => sample_rowGrades hd hm (h.sample i)
  obtain ⟨hA,hB,hC,hD⟩ := h.values.2.1
  exact ⟨hA.graded (fun i => (hg i).1),hB.graded (fun i => (hg i).2.1),
    hC.graded (fun i => (hg i).2.2.1),hD.graded (fun i => (hg i).2.2.2)⟩

end Move
end CriticalFeedback.Dilation
