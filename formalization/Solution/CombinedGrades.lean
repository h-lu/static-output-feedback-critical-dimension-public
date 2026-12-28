module

public import Solution.NodeInterpolation
public import Solution.RowBounds

/-! # The interpolation grade and the exceptional highest coefficient -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)}

theorem equalOdd.dims (h : equalOdd d) (hd : d.valid) :
    let s := layout d
    xDef d = 0 ∧ yDef d = 1 ∧ lam d = 1 ∧ s.h = 2*ell d ∧ s.H = ell d ∧
    s.w₀ = 2*ell d-2 ∧ s.g = d.a ∧ s.dG = 2*d.a ∧ jBase s = d.a := by
  have hm : d.moving := .inl h.1
  obtain ⟨hx,_,_,_,_,_,_,hh,hj,hw,_,ho,_⟩ := gradeTable d hd hm
  obtain ⟨hx',hy'⟩ := ho h.1
  have hl := lam_eq hd hm
  have he := h.1.1
  have ha := h.2
  have hg : (layout d).g = d.a := by rw [layout_O h.1]
  have hb : (layout d).dG = 2*d.a := by rw [layout_O h.1];dsimp only [Size.D];omega
  dsimp only [jBase]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,hg,hb,by omega⟩

theorem extra_deficit (hd : d.valid) (hm : d.moving) (hn : ¬equalOdd d) :
    lam d < xDef d + yDef d := by
  obtain ⟨_,_,hy,_,_,_,_,_,_,_,_,ho,_⟩ := gradeTable d hd hm
  rw [lam_eq hd hm]
  rcases hm with h|h|h
  · have he := h.1
    have ha := h.2.2.1
    have hp := h.2.2.2
    have ht : d.a ≠ d.b := fun ha => hn ⟨h,ha⟩
    have := (ho h).1
    omega
  · rw [h.1];omega
  rw [h.1];omega

theorem second.JW_grade (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    gradeM ((ell d:ℤ)-xDef d-yDef d) z.J₀ ∧
    gradeM ((ell d:ℤ)-xDef d-yDef d-1+lam d) z.W₁ := by
  obtain ⟨q,x,hx⟩ := h.forms hd hm
  have hg := fun i => (hx.sample i).form_grades (valid hd hm) (hx.valid i)
  obtain ⟨_,_,_,_,_,_,_,_,hj,hw,_⟩ := gradeTable d hd hm
  have ht := lam_cases hd hm
  constructor
  · intro i j
    exact grade.limit (hx.mainJ i j).coeffs (Eventually.of_forall fun a =>
      (((hg a).1 i j).selected (show 0 ≤ 1 by decide)).unsquare (by omega))
  intro i j
  exact grade.limit (hx.smallW i j).coeffs (Eventually.of_forall fun a =>
    ((((hg a).2 i j).selected (show 1-lam d ≤ 1 by omega)).unsquare (by omega)).scale _)

theorem second.JW_low (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    gradeM ((ell d:ℤ)-1) z.J₀ ∧ gradeM ((ell d:ℤ)-1) z.W₁ := by
  have hy := (gradeTable d hd hm).2.2.1
  have hl := lam_cases hd hm
  obtain ⟨hj,hw⟩ := h.JW_grade hd hm
  exact ⟨fun i j => (hj i j).mono (by omega),fun i j => (hw i j).mono (by omega)⟩

@[expose] def interpolant (d : Size) (γ : ℝ) (z : SecondData (layout d)) :=
  if d.e = 1 ∧ d.a = d.b then combined d γ z - scaleM (E d) (leadingForm d z) else combined d γ z

theorem interpolant_equal (ho : equalOdd d) :
    interpolant d γ z = combined d γ z - scaleM (E d) (leadingForm d z) :=
  ite_eq_left ⟨ho.1.1,ho.2⟩

theorem interpolant_regular (hm : d.moving) (hn : ¬equalOdd d) :
    interpolant d γ z = combined d γ z := by
  apply ite_eq_right
  rintro ⟨he,ha⟩
  rcases hm with h|h|h
  · exact hn ⟨h,ha⟩
  all_goals have := h.1;omega

theorem second.interpolant_grade (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    gradeM ((ell d:ℤ)-1) (interpolant d γ z) := by
  obtain ⟨hj,hw⟩ := h.JW_low hd hm
  intro i j
  have ht := (hj i j).scale (κ d*γ)
  by_cases ho : equalOdd d
  · rw [interpolant_equal ho,combined,Matrix.sub_apply,Matrix.add_apply]
    have hl := ell_ge hd
    obtain ⟨he,hE,_⟩ := node_degrees hd hm
    have h₁ : grade (ell d) (E d) := grade_nat.mpr hE.le
    have ha := (weight_grade d).mul (hw i j)
    apply grade.drop
    · exact ((ha.mono (by omega)).add (ht.mono (by omega))).sub
        ((h₁.mul (grade.const _)).mono (by omega))
    change (_ + C (κ d * γ) * z.J₀ i j - E d * C ((z.W₁ i j).coeff (ell d-1))).coeff _ = _
    rw [coeff_sub,coeff_add,ht.coeff_zero (by omega),add_zero,coeff_mul_C,
      show (E d).coeff (ell d) = 1 from hE ▸ he.coeff_natDegree,one_mul]
    change (weightP d * z.W₁ i j).coeff _ - _ = _
    rw [sub_eq_zero]
    have hp : (weightP d).coeff 1 = 1 := by simp [weightP,ho.1.1]
    have hc := coeff_mul_add_eq_of_natDegree_le (weightP_degree d)
      (grade_nat.mp ((hw i j).mono (show (ell d:ℤ)-1 ≤ ↑(ell d-1:ℕ) by omega)))
    rwa [show 1+(ell d-1) = ell d by omega,hp,one_mul] at hc
  rw [interpolant_regular hm ho,combined,Matrix.add_apply]
  have hl := extra_deficit hd hm ho
  exact (((weight_grade d).mul ((h.JW_grade hd hm).2 i j)).mono (by omega)).add ht

end CriticalFeedback.Dilation.Move

