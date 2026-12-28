module

public import Solution.WedgeLimits

/-! # Splitting endpoint evaluations into columns in the squared variable -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {s : Lists} {v : Values s} {γ : ℝ} {u : Bool} {z : SecondData (layout d)}

theorem atA (v : Values s) : atRow v v.rows.A (nA s) := .inl ⟨rfl,rfl⟩
theorem atB (v : Values s) : atRow v v.rows.B (nB s) := .inr (.inl ⟨rfl,rfl⟩)
theorem atC (v : Values s) : atRow v v.rows.C (nC s) := .inr (.inr (.inl ⟨rfl,rfl⟩))
theorem atD (v : Values s) : atRow v v.rows.D (nD s) := .inr (.inr (.inr ⟨rfl,rfl⟩))

theorem second.AB (h : second d γ u z) (hd : d.valid) (hm : d.moving) :
    let v := z.v
    applyV v.R v.Astar = C v.α * E d ∧ applyV v.S v.Bstar = C v.α * E d ∧
    applyV v.S v.Astar = 0 ∧ applyV v.R v.Bstar = 0 := by
  obtain ⟨_,_,_,_,_,ha,hb,_⟩ := endpoints d hd hm _ _ _ h
  rw [applyV_sqV,← sqSub_C z.v.α,← sqSub_mul] at ha
  rw [applyV_sqV,mul_assoc,← sqSub_C z.v.α,← sqSub_mul] at hb
  dsimp only [Values.R,Values.S]
  constructor
  · simpa only [evenPart_add,evenPart_sqSub,evenPart_X_sqSub,add_zero] using congrArg evenPart ha
  refine ⟨?_,?_,?_⟩
  · simpa only [oddPart_add,oddPart_sqSub,oddPart_X_sqSub,zero_add] using congrArg oddPart hb
  · simpa only [oddPart_add,oddPart_sqSub,oddPart_X_sqSub,zero_add] using congrArg oddPart ha
  simpa only [evenPart_add,evenPart_sqSub,evenPart_X_sqSub,add_zero] using congrArg evenPart hb

theorem second.CD (h : second d γ u z) (hd : d.valid) (hm : d.moving) :
    let v := z.v
    sqSub (applyV v.R v.Cstar + X*applyV v.S v.Dstar) +
      X*sqSub (applyV v.S v.Cstar + applyV v.R v.Dstar) =
    X^lam d * sqSub (C v.β * Q d) := by
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := endpoints d hd hm _ _ _ h
  rw [applyV_add,applyV_scaleV,applyV_sqV,applyV_sqV] at he
  dsimp only [Values.R,Values.S]
  simp only [sqSub_add,sqSub_mul,sqSub_X,sqSub_C]
  linear_combination he

theorem second.column_grades (h : second d γ u z) (hd : d.valid) (hm : d.moving) :
    let v := z.v
    let s := layout d
    grade ((s.H:ℤ)+xDef d) (applyV v.R v.Cstar) ∧
    grade ((s.H':ℤ)+xDef d) (applyV v.S v.Cstar) ∧
    grade ((s.H:ℤ)+yDef d-1-lam d) (applyV v.R v.Dstar) ∧
    grade ((s.H':ℤ)+yDef d-1-lam d) (applyV v.S v.Dstar) := by
  obtain ⟨_,hr,hs,⟨_,_,hc,he⟩,hk,_⟩ := endpoints d hd hm _ _ _ h
  have ht := hk _ _ (atC _)
  have hu := hk _ _ (atD _)
  dsimp only [Values.Cstar,Values.Dstar]
  exact ⟨(hr.saving hc (fun i hi => (ht i hi).1)).mono (by omega),
    (hs.saving hc (fun i hi => (ht i hi).2)).mono (by omega),
    (hr.saving he (fun i hi => (hu i hi).1)).mono (by omega),
    (hs.saving he (fun i hi => (hu i hi).2)).mono (by omega)⟩

theorem second.columns (h : second d γ u z) (hd : d.valid) (hm : d.moving) :
    ∃ b c e, Move.columns d z.v b c e := by
  have he := h.CD hd hm
  dsimp only at he
  obtain ⟨hrc,hsc,hrd,hsd⟩ := h.column_grades hd hm
  obtain ⟨hx,hy,_,_,_,_,_,_,_,_,_,hO,_⟩ := gradeTable d hd hm
  have hl := lam_eq hd hm
  have := deficit_bounds hd hm
  by_cases ho : d.e = 1
  · have ht := hO (show d.typeO by
      rcases hm with h|h|h
      · exact h
      all_goals exact False.elim (by have := h.1;omega))
    rw [hl,ho,pow_one] at he
    have he₀ := congrArg evenPart he
    have he₁ := congrArg oddPart he
    simp only [evenPart_add,evenPart_sqSub,evenPart_X_sqSub,add_zero] at he₀
    simp only [oddPart_add,oddPart_sqSub,oddPart_X_sqSub,zero_add] at he₁
    refine ⟨_,_,_,hrd.mono (by omega),hsc.mono (by omega),hsd.mono (by omega),?_⟩
    rw [ite_eq_left ho]
    exact ⟨add_eq_zero_iff_eq_neg.mp he₀,rfl,rfl,rfl,(add_comm _ _).trans he₁⟩
  have hz : lam d = 0 := by have := lam_cases hd hm;omega
  rw [hz,pow_zero,one_mul] at he
  have he₀ := congrArg evenPart he
  have he₁ := congrArg oddPart he
  simp only [evenPart_add,evenPart_sqSub,evenPart_X_sqSub,add_zero] at he₀
  simp only [oddPart_add,oddPart_sqSub,oddPart_X_sqSub,zero_add] at he₁
  have ha := add_eq_zero_iff_eq_neg.mp he₁
  refine ⟨_,_,_,hsd.mono (by omega),hrc.mono (by omega),show grade _ (applyV z.v.R z.v.Dstar) from ?_,?_⟩
  · by_cases hxy : xDef d = yDef d
    · exact hrd.mono (by omega)
    -- The other grade uses the equality of the two opposite entries.
    have hg : grade ((ell d:ℤ)-1-lam d) (applyV z.v.R z.v.Dstar) := by
      rw [← neg_neg (applyV z.v.R z.v.Dstar),← ha]
      simpa only [grade,neg_eq_zero,natDegree_neg] using
        (hsc.mono (show (↑(layout d).H':ℤ)+xDef d ≤ (ell d:ℤ)-1-lam d by omega))
    exact hg
  rw [ite_eq_right ho]
  exact ⟨rfl,ha,rfl,rfl,he₀⟩

end CriticalFeedback.Dilation.Move
