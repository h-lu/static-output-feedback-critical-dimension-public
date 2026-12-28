module

public import Solution.ReciprocalRoots

/-! # Normalized dilation at the scale of the nodes -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

open CriticalFeedback.Dilation (dilHom dilHom_inv coeffNorm_scale coeffNorm_pos)
variable {q : RPoly} {t : ℝ}

theorem scale_positive (hq : q ≠ 0) (ht : t ≠ 0) : 0 < coeffNorm (dilate t q) := by
  apply coeffNorm_pos
  intro he
  change dilHom t q = 0 at he
  exact hq (by rw [← dilHom_inv ht q,he,map_zero])

theorem unitScale_unit (hq : q ≠ 0) (ht : t ≠ 0) : coeffNorm (unitScale t q) = 1 := by
  have h := scale_positive hq ht
  rw [unitScale,coeffNorm_scale,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

theorem unitScale_bound (t : ℝ) (q : RPoly) : (unitScale t q).natDegree ≤ q.natDegree :=
  (natDegree_C_mul_le _ _).trans (dil_degree _ _)

theorem compact_unitScale {q : ℕ → RPoly} {n : ℕ}
    (hq : ∀ᶠ i in atTop, q i ≠ 0 ∧ (q i).natDegree ≤ n ∧ ρ i ≠ 0) :
    ∃ (φ : ℕ → ℕ) (p : RPoly), StrictMono φ ∧ coeffNorm p = 1 ∧
      PolyLimit n (fun i => unitScale (ρ (φ i)) (q (φ i))) p := by
  obtain ⟨θ,hθ,h⟩ := extraction_of_frequently_atTop hq.frequently
  obtain ⟨φ,p,hφ,hp,hn⟩ := compact_norm_one
    (u := fun i => unitScale (ρ (θ i)) (q (θ i)))
    (fun i => (unitScale_bound _ _).trans (h i).2.1)
    (fun i => unitScale_unit (h i).1 (h i).2.2)
  exact ⟨_,p,hθ.comp hφ,hn,hp⟩

theorem unit_product (x : Core) (a : ℕ) (e : Grades) (t : ℝ) :
    C (x.T e a (-1) t)⁻¹ * dilate t (x.H e a (-1)) =
      unitScale t (x.barC e) * unitScale t (x.barD e a (-1)) *
        dilate (-1) (unitScale t (x.barD e a (-1))) := by
  rw [scaled_H,unitScale,unitScale,dilate_scale,Core.T,mul_inv,← inv_pow,map_mul,map_pow]
  ring

theorem unit_product_limit {c D : RPoly}
    (hc : PolyLimit e.g (fun i => unitScale (ρ i) ((v i).core.barC e)) c)
    (hd : PolyLimit (e.M a) (fun i => unitScale (ρ i) ((v i).core.barD e a (-1))) D) :
    PolyLimit (e.g+2*e.M a)
      (fun i => C ((v i).core.T e a (-1) (ρ i))⁻¹ * dilate (ρ i) ((v i).core.H e a (-1)))
      (Hsharp c D) := by
  have he := (hc.prod hd).prod (dilated_limit hd (l := fun _ => -1) tendsto_const_nhds)
  rw [dil_minus D] at he
  simpa only [two_mul,← add_assoc,unit_product,Hsharp,negArg] using he

theorem Core.ok.barC_ne {x : Core} (hx : x.ok e) : x.barC e ≠ 0 :=
  mt reflect_eq_zero_iff.mp (of_norm_one hx.2.2.2.2.1)

theorem Core.ok.barD_ne {x : Core} (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) :
    x.barD e a (-1) ≠ 0 :=
  mt reflect_eq_zero_iff.mp (hx.DY_ne ha hg (by norm_num : (-1:ℝ) ≠ 0)).1

theorem Core.ok.T_pos {x : Core} (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (hp : 0 < t) :
    0 < x.T e a (-1) t :=
  mul_pos (scale_positive hx.barC_ne hp.ne') (pow_pos (scale_positive (hx.barD_ne ha hg) hp.ne') _)

theorem recovered.compact_both (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) :
    ∃ (φ : ℕ → ℕ) (c D : RPoly), StrictMono φ ∧ coeffNorm c = 1 ∧ coeffNorm D = 1 ∧
      PolyLimit e.g (fun i => unitScale (ρ (φ i)) ((v (φ i)).core.barC e)) c ∧
      PolyLimit (e.M a) (fun i => unitScale (ρ (φ i)) ((v (φ i)).core.barD e a (-1))) D := by
  obtain ⟨φ,c,hφ,hn,hc⟩ := compact_unitScale (ρ := ρ) (q := fun i => (v i).core.barC e)
    (n := e.g) (h.2.1.mono fun i hi => ⟨hi.2.1.1.barC_ne,
      natDegree_reflect_le.trans (max_le le_rfl hi.2.1.1.c_bound),hi.1.ne'⟩)
  obtain ⟨ψ,D,hψ,hn',hd⟩ := compact_unitScale
    (ρ := ρ ∘ φ) (q := fun i => (v (φ i)).core.barD e a (-1)) (n := e.M a)
    ((h.along hφ.tendsto_atTop).2.1.mono fun i hi => ⟨hi.2.1.1.barD_ne ha hg,
      natDegree_reflect_le.trans (max_le le_rfl (hi.2.1.1.D_bound ha _)),hi.1.ne'⟩)
  exact ⟨_,c,D,hφ.comp hψ,hn,hn',hc.along hψ.tendsto_atTop,hd⟩

end CriticalFeedback.Reflection
