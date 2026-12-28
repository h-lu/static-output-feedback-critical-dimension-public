module

public import Solution.MoveGrades
public import Support.Bounds

/-! # Parity deficits and the four reduced sizes -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {s : Lists}

theorem Lists.valid.h_pos (hs : s.valid) : 0 < s.h := by
  have h := hs.2.2.1
  exact lt_of_lt_of_le (Nat.mul_pos hs.1 (by omega : 0 < s.dF+1-s.f)) (Nat.le_add_right _ _)

namespace Move
variable {d : Size}

theorem deficit_O (ho : d.typeO) : (layout d).ΔF = (d.b:ℤ)-d.a := by
  rw [layout_O ho,Lists.ΔF];dsimp [Size.D];omega

theorem deficit_M (hm : d.typeM) : (layout d).ΔF = (d.b:ℤ)-d.a := by
  rw [layout_M hm,Lists.ΔF];dsimp [Size.D];omega

theorem deficit_N (hd : d.valid) (hn : d.typeN) : (layout d).ΔF = (d.a:ℤ)-d.b-1 := by
  rw [layout_N hn,Lists.ΔF];dsimp [Size.D];have := hd.1;omega

theorem deficit_nonneg (hd : d.valid) (hm : d.moving) : 0 ≤ (layout d).ΔF := by
  rcases hm with ho|hm|hn
  · rw [deficit_O ho];have := ho.2.2.1;omega
  · rw [deficit_M hm];have := hm.2.2;omega
  rw [deficit_N hd hn];have := hn.2.2;omega

theorem deficit_eq (hd : d.valid) (hm : d.moving) :
    xDef d = ((layout d).ΔF+1)/2 ∧ (yDef d:ℤ) = (layout d).ΔF/2+1 := by
  have hs := valid hd hm
  have h := hs.j
  rw [(grades hd hm).1] at h
  have := deficit_nonneg hd hm
  have := hs.h_pos
  unfold xDef yDef Lists.H Lists.H'
  unfold Lists.ΔF at *
  omega

theorem gradeTable : GradeTable := by
  intro d hd hm
  dsimp only
  have hs := valid hd hm
  have hf := hs.j
  have hg := hs.w
  rw [(grades hd hm).1] at hf
  rw [(grades hd hm).2] at hg
  have hj := hs.j₀.2
  have hw := hs.w₀.2
  have ht := ell_eq hd hm
  have hl := lam_eq hd hm
  have h₁ := hd.2.2.1
  have hh := hs.h_pos
  have hn := deficit_nonneg hd hm
  obtain ⟨hx,hy⟩ := deficit_eq hd hm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try
    simp only [Nat.even_iff,Nat.odd_iff,xDef,yDef,Lists.H,Lists.H',Lists.ΔF,Lists.ΔG] at *
    omega
  · intro ho
    have he := deficit_O ho
    have := ho.2.2.2
    omega
  · intro ho
    have he := deficit_M ho
    omega
  · intro ho
    have he := deficit_N hd ho
    omega

end Move
end CriticalFeedback.Dilation
