module

public import Solution.ParityCompact

/-! # First limits at fixed dilation, with both pairs of parity rows normalized -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {J W : RPoly} {x : ℕ → Sample s}

theorem tendsTo.along {φ : ℕ → ℕ} (h : tendsTo s q J W x) (hφ : StrictMono φ) :
    tendsTo s q J W (x ∘ φ) :=
  ⟨fun _ => h.1 _,h.2.1.along hφ.tendsto_atTop,h.2.2.along hφ.tendsto_atTop⟩

theorem sampleAt.form_grades {x : Sample s} (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q) :
    gradeM s.j₀ (MJ s q x) ∧ gradeM s.w₀ (MW s q x) := by
  obtain ⟨_,_,_,hj,hw,_⟩ := deletionIdentity _ _ _ hs hq hx
  exact ⟨hj,hw⟩

theorem scalar_of_product {u v : ℕ → RPoly} {p r : RPoly} {a : ℕ → ℝ}
    (hu : CoeffTendsto atTop u p) (hv : CoeffTendsto atTop v r) (hr : r ≠ 0)
    (he : ∀ i, u i = C (a i)*v i) : ∃ b, Tendsto a atTop (𝓝 b) := by
  have hn : r.coeff r.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hr
  refine ⟨_,((hu r.natDegree).div (hv _) hn).congr' ?_⟩
  filter_upwards [(hv _).eventually_ne hn] with i hi
  rw [Pi.div_apply,he,coeff_C_mul,mul_div_cancel_right₀ _ hi]

theorem scalar_of_evaluation {n k l r : ℕ} {U V : Vec n} {u v : ℕ → Vec n}
    {j : ℕ → RPoly} {a : ℕ → ℝ}
    (hu : vlim k u U) (hv : vlim l v V) (hj : CoeffTendsto atTop j J) (hn : J ≠ 0)
    (he : ∀ i, applyV (u i) (v i) = C (a i)*X^r*j i) :
    ∃ b, Tendsto a atTop (𝓝 b) :=
  scalar_of_product (hu.apply hv).coeffs ((CoeffTendsto.const _ (X^r)).mul hj)
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn) (fun i => (he i).trans (mul_assoc _ _ _))

namespace Move
variable {d : Size} {γ : ℝ}

theorem limits.along {a : ℕ → Values s} {v : Values s} {φ : ℕ → ℕ}
    (h : limits s a v) (hφ : StrictMono φ) : limits s (fun i => a (φ i)) v :=
  ⟨h.1.along hφ,h.2.1.along hφ,h.2.2.1.comp hφ.tendsto_atTop,h.2.2.2.comp hφ.tendsto_atTop⟩

theorem values_compact (hs : s.valid) (hq : validQ q) (hJ : J ≠ 0) (hW : W ≠ 0)
    (hx : tendsTo s q J W x) (hp : ∀ i, prepared s q true (x i)) :
    ∃ (φ : ℕ → ℕ) (v : Values s), StrictMono φ ∧ limits s (fun i => valuesAt s q (x (φ i))) v := by
  obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (hx.1 i).Ugrade hs) (fun i => (hp i).1)
  obtain ⟨ψ,F,hψ,hf⟩ := raw_compact (pow_ne_zero (nA s) hq.delta) (pow_ne_zero (nB s) hq.delta)
    (fun i => (hx.1 (φ i)).1.1) (fun i => (hp _).2.1)
  obtain ⟨ρ,G,hρ,hg⟩ := raw_compact (pow_ne_zero (nD s) hq.delta) (pow_ne_zero (nC s) hq.delta)
    (fun i => (hx.1 (φ (ψ i))).1.2.1) (fun i => (hp _).2.2)
  have h := hφ.comp (hψ.comp hρ)
  have hu' := hu.along (hψ.comp hρ)
  have hf' := hf.along hρ
  have hy := hx.along h
  obtain ⟨Z,hZ⟩ := table_of_raw (x := x ∘ φ ∘ ψ ∘ ρ) (q := q) hf' hg
  obtain ⟨a,ha⟩ := scalar_of_evaluation hu' (hf'.dilate (tendsto_const_nhds (x := q^s.f)))
    hy.2.1.coeffs hJ (fun i => (hy.1 i).J)
  obtain ⟨b,hb⟩ := scalar_of_evaluation hu' (hg.dilate (tendsto_const_nhds (x := q^s.g)))
    hy.2.2.coeffs hW (fun i => (hy.1 i).W)
  exact ⟨_,⟨U,Z,a,b⟩,h,hu',hZ,ha,hb⟩

theorem firstLimits : FirstLimits := by
  intro d hd hm γ
  obtain ⟨r,hr,h⟩ := separation_near hd hm γ
  refine ⟨r,hr,?_⟩
  intro q hq hr' hx
  have hs := valid hd hm
  obtain ⟨_,_,hj,hw⟩ := targets hd hm (center γ q)
  obtain ⟨x,hx,hp⟩ := prepare_sequence hs hq hj hw hx
  obtain ⟨φ,v,hφ,hv⟩ := values_compact hs hq hj hw hx hp
  have hy := hx.along hφ
  obtain ⟨ψ,A,B,hψ,ha,hb⟩ := (h _ hq hr' _ _ hy.2.1 hy.2.2).compact
    (fun i => ((hy.1 i).form_grades hs hq).1) (fun i => ((hy.1 i).form_grades hs hq).2)
    (hv.1.divided (q := q)) (fun i => (hy.1 i).divided hs hq)
  exact ⟨⟨v,A,B⟩,hq,_,hy.along hψ,fun i => hp _,hv.along hψ,ha,hb⟩

variable {u : Bool} {a : FirstData (layout d)}

theorem first.valid (h : first d γ q u a) : validQ q := h.1

theorem first.isometry (h : first d γ q u a) : isometry a.v.U := by
  obtain ⟨_,_,_,hp,hv,_⟩ := h
  exact hv.1.isometry (fun i => (hp i).1)

theorem first.grades (h : first d γ q u a) :
    gradeV (layout d).h a.v.U ∧ gradeM (layout d).j₀ a.MJ ∧ gradeM (layout d).w₀ a.MW := by
  obtain ⟨_,_,_,_,hv,hj,hw⟩ := h
  exact ⟨hv.1.grade,hj.grade,hw.grade⟩

theorem first.divided (h : first d γ q u a) (hs : (layout d).valid) :
    Dilation.divided q a.v.U =
      scaleM (Move.J d (center γ q)) a.MJ + scaleM (Move.W d (center γ q)) a.MW := by
  obtain ⟨hq,x,hx,_,hv,hj,hw⟩ := h
  exact (hv.1.divided (q := q)).unique ((hj.mul hx.2.1).add (hw.mul hx.2.2))
    (fun i => (hx.1 i).divided hs hq)

end Move
end CriticalFeedback.Dilation
