module

public import Solution.TopBasisDegree
public import Solution.CoreBounds

/-! # Degree relation for the two scalar polynomials, including all possible losses -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {x : Core} {lam : ℝ}

theorem Core.ok.degrees (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0) :
    e.p₀ a ≤ (x.Y a lam).natDegree ∧ (x.Y a lam).natDegree < e.M a ∧
    (x.D a lam).natDegree = (x.Y a lam).natDegree+1 := by
  have hn := (hx.DY_ne ha hg hl).2
  obtain ⟨hp,ht,hd,_⟩ := (core_expansion ha hg hx lam).top hn
  have he : (C (μ a)*X*x.Y a lam).natDegree = (x.Y a lam).natDegree+1 := by
    rw [mul_assoc,natDegree_C_mul (mu_pos _).ne',natDegree_X_mul hn]
  refine ⟨hp,ht,?_⟩
  have h := natDegree_sub_eq_left_of_natDegree_lt (hd.trans_lt (by omega :
    (x.Y a lam).natDegree-2 < (C (μ a)*X*x.Y a lam).natDegree))
  rw [sub_sub_cancel] at h
  exact h.trans he

theorem lowering : Lowering := by
  intro a e x lam ha hg hx hl
  obtain ⟨hd,hy⟩ := hx.DY_ne ha hg hl
  obtain ⟨hp,ht,he⟩ := hx.degrees ha hg hl
  have hb := (hg.basis_bounds ha).2.2.1
  have h := core_expansion ha hg hx lam
  obtain ⟨c,hc,hh,hk⟩ := h
  refine ⟨hy,hd,⟨c,fun i hi => by_contra fun hn => hi.not_ge (hc i hn).1,hh,?_⟩,
    (x.Y a lam).natDegree-e.p₀ a,by omega,by omega,he,by omega⟩
  rw [← hk,sub_sub_cancel]

end CriticalFeedback.Reflection
