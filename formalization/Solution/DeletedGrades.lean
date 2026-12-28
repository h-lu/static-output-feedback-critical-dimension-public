module

public import Solution.DeletedParity

/-! # Sharp degrees for the extra covector and its contraction with the next B row -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n j : ℕ} {b k : ℤ} {R Y : Vec n}

theorem gradeV.saving_int (h : gradeV k R) (hy : gradeV b Y)
    (hk : ∀ i < j, applyV R (deriv Y i) = 0) :
    grade (k+b-2*j) (applyV R (deriv Y j)) := by
  by_cases hn : 0 ≤ k
  · lift k to ℕ using hn
    exact h.saving hy hk
  have hz : R = 0 := funext fun i => (h i).resolve_right (by omega)
  exact .inl (by rw [hz,applyV_comm,applyV_zero])

namespace Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)} {T : Form (layout d).n}

theorem fullLimit.B_grade (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    gradeV (2*(ell d:ℤ)-xDef d-yDef d-1+lam d) (insertV T (sqV z.v.Bstar)) := by
  have hs := valid hd hm
  obtain ⟨q,x,hf,ht⟩ := h.actual hd hm
  let s := layout d
  have hb := (hf.values.2.1.2.1.deriv (nB s)).square
  intro r
  apply grade.limit (ht.insert hb r).coeffs
  refine Eventually.of_forall fun i => ?_
  have hc := (insertionCosts _ _ _ hs (hf.valid i) (hf.sample i)).2.2.1
  obtain ⟨_,b,_,_,_,hB,_⟩ := row_selections hs (q i) (x i)
  have hg := (hc ((s.f-1)%2) (nB s) b (by omega)).1 r
  change grade _ (insertV (sampleMW s (q i) (x i))
    (sqV (deriv (rowTable s (q i) (x i)).B (nB s))) r)
  rw [sampleMW,insert_scaleM,hB,deriv_scale]
  apply (hg.scale _).mono
  obtain ⟨_,_,_,_,_,he,_,_,hj,hw,_⟩ := gradeTable d hd hm
  have := hs.1
  unfold Lists.ΔF at he
  dsimp only [nB,s]
  omega

theorem fullLimit.Z_grade (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    gradeV (zGrade d) (Z₀ d z) := by
  have he : yDef d ≤ xDef d + 1 := by
    obtain ⟨_,_,_,ha,hb,_⟩ := gradeTable d hd hm
    rcases Nat.even_or_odd (layout d).h with ht|ht
    · exact (ha ht).le
    rw [hb ht];omega
  have hl := lam_eq hd hm
  have h₀ := hd.2.2.1
  intro i
  have hh := (h.B_grade hd hm i).selected (show 1-lam d ≤ 1 by omega)
  have hi := insert_parity T z.v.Bstar (by omega : 1-lam d ≤ 1)
  rw [h.part] at hi
  change grade _ (X^(1-lam d) * sqSub (Dilation.part (1-lam d) (insertV T (sqV z.v.Bstar)) i)) at hh
  rw [hi,← h.exactZ hd hm,scaleV] at hh
  apply (hh.unsquare (b := zGrade d + lam d) ?_).strip.mono (by omega)
  unfold zGrade
  split
  next ho =>
    have hO : d.typeO := hm.resolve_right (by rintro (h|h) <;> exact zero_ne_one (h.1.symm.trans ho))
    obtain ⟨hx,hy⟩ := (gradeTable d hd hm).2.2.2.2.2.2.2.2.2.2.2.1 hO
    omega
  omega

theorem fullLimit.Z_next (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    grade ((ell d:ℤ)-3) (applyV (Z₀ d z) (deriv z.v.Bstar 1)) := by
  have hl := lam_cases hd hm
  have hb := ((testDegrees d hd hm _ _ _ h.second).2.1 _ le_rfl).2.2.2
  change grade _ (X^(1-lam d) * sqSub (applyV (insertV z.W₁ z.v.Bstar) (deriv z.v.Bstar 1))) at hb
  rw [← h.exactZ hd hm,scaleV_applyV] at hb
  exact (hb.unsquare (b := (ell d:ℤ)-3+lam d) (by omega)).strip.mono (by omega)

end Move
end CriticalFeedback.Dilation
