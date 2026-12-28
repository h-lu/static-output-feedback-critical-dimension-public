module

public import Solution.TwoDerivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The argument on the positive imaginary axis

Each real negative root contributes a continuous arctangent starting at
zero and tending to π/2. Distinct levels will suffice to count the roots
of the odd part.
-/

public section
noncomputable section
open Polynomial Filter Topology Real

namespace CriticalFeedback.Two
variable {f : RPoly}

theorem NegativeRoots.linear_factor (h : NegativeRoots f) (hf : 0 < f.natDegree) :
    ∃ (a : ℝ) (g : RPoly), 0 < a ∧ f = (X - C (-a))*g ∧
      g.natDegree+1 = f.natDegree ∧ NegativeRoots g := by
  have hp : 0 < (f.map Complex.ofRealHom).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_map]; exact hf)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hp.ne'
  rw [IsRoot, eval_map] at hz
  obtain ⟨hi,hr⟩ := h z hz
  have he : Complex.ofRealHom z.re = z := Complex.ext (by simp) (by simp [hi])
  have hx : f.IsRoot z.re := by
    apply Complex.ofRealHom.injective
    rw [← eval₂_at_apply, he, hz, map_zero]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hx
  have hn : f ≠ 0 := ne_zero_of_natDegree_gt hf
  rw [hg] at hn
  refine ⟨-z.re,g,neg_pos.mpr hr,by rw [neg_neg,hg],?_,?_⟩
  · rw [hg, natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      natDegree_X_sub_C, Nat.add_comm]
  · intro w hw
    exact h w (by rw [hg, eval₂_mul,hw,mul_zero])

@[expose] def axis (f : RPoly) (t : ℝ) : ℂ :=
  f.eval₂ Complex.ofRealHom (Complex.I * (t : ℂ))

theorem axis_im (f : RPoly) (t : ℝ) :
    (axis f t).im = t * (oddPart f).eval (-(t^2)) := by
  have he : (Complex.I * (t : ℂ))^2 = Complex.ofRealHom (-(t^2)) := by
    rw [mul_pow,Complex.I_sq]
    simp
  rw [axis]
  conv_lhs =>
    rw [parts_eq f]
  simp only [eval₂_add,eval₂_mul,sqSub,eval₂_comp,eval₂_pow,eval₂_X,he,eval₂_at_apply]
  simp

theorem angle_step (a t θ r : ℝ) (ha : 0 < a) (z : ℂ)
    (hx : z.re = r * cos θ) (hy : z.im = r * sin θ) :
    let w := (Complex.I * (t : ℂ) - Complex.ofRealHom (-a)) * z
    ∃ s : ℝ, w.re = s * cos (arctan (t/a) + θ) ∧ w.im = s * sin (arctan (t/a) + θ) := by
  have ht := tan_arctan (t/a)
  rw [tan_eq_sin_div_cos] at ht
  have hc := (cos_arctan_pos (t/a)).ne'
  have he := (div_eq_div_iff hc ha.ne').mp ht
  refine ⟨a*r/cos (arctan (t/a)),?_,?_⟩ <;>
    simp [Complex.mul_re,Complex.mul_im,hx,hy,cos_add,sin_add] <;>
    field_simp
  · linear_combination r * sin θ * he
  · linear_combination -r * cos θ * he

theorem NegativeRoots.angle {f : RPoly} (h : NegativeRoots f) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧
      Tendsto θ atTop (𝓝 (f.natDegree * (π/2))) ∧
      ∀ t : ℝ, ∃ r : ℝ, (axis f t).re = r * cos (θ t) ∧ (axis f t).im = r * sin (θ t) := by
  by_cases hf : f.natDegree = 0
  · refine ⟨fun _ => 0, continuous_const,rfl,by simp [hf],?_⟩
    intro t
    refine ⟨f.coeff 0,?_⟩
    have he : axis f t = Complex.ofRealHom (f.coeff 0) := by
      rw [axis]
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hf]
      rw [eval₂_C]
    simp [he]
  obtain ⟨a,g,ha,he,hg,hg'⟩ := h.linear_factor (Nat.pos_of_ne_zero hf)
  obtain ⟨θ,ht,hz,hl,hθ⟩ := hg'.angle
  refine ⟨fun t => arctan (t/a) + θ t,
    (Real.continuous_arctan.comp (continuous_id.div_const _)).add ht,
    by simp [hz],?_,?_⟩
  · have h1 := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const ha)
    rw [← hg,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact h1.add hl
  · intro t
    obtain ⟨r,hx,hy⟩ := hθ t
    have he' : axis f t = (Complex.I * (t : ℂ) - Complex.ofRealHom (-a)) * axis g t := by
      rw [axis, he, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
      rfl
    rw [he']
    exact angle_step _ _ _ _ ha _ hx hy
termination_by f.natDegree
decreasing_by omega

theorem angle_level {θ : ℝ → ℝ} {b c : ℝ} (ht : Continuous θ) (hz : θ 0 = 0)
    (hl : Tendsto θ atTop (𝓝 b)) (hc : 0 < c) (hb : c < b) :
    ∃ t : ℝ, 0 < t ∧ θ t = c := by
  obtain ⟨x,hx,hy⟩ := ((eventually_gt_atTop 0).and (hl.eventually (lt_mem_nhds hb))).exists
  exact intermediate_value_Ioo hx.le ht.continuousOn ⟨by rw [hz]; exact hc,hy⟩ |>.imp
    (fun t he => ⟨he.1.1,he.2⟩)

end CriticalFeedback.Two
