module

public import Solution.HighComparison

/-! # First limits of both rows and the scalar evaluation -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {n a b : ℕ} {u v : ℕ → Vec n} {U V : Vec n}

theorem vlim.dilate {q : ℕ → ℝ} {r : ℝ} (hu : vlim a u U) (hq : Tendsto q atTop (𝓝 r)) :
    vlim a (fun i => dil (q i) (u i)) (dil r U) := by
  intro j
  refine ⟨grade_nat.mp ((hu.grade j).dilHom _),?_,dilate_limit hq (hu j).coeffs⟩
  filter_upwards [hu.eventually] with i hi
  exact grade_nat.mp ((hi j).dilHom _)

theorem vlim.coeff (hu : vlim a u U) (k : ℕ) :
    vlim 0 (fun i => constV (vCoeff (u i) k)) (constV (vCoeff U k)) := fun j =>
  (CoeffTendsto.scalar ((hu j).coeffs k)).in_grade (Eventually.of_forall fun _ => (natDegree_C _).le)

theorem vlim.unit (hu : vlim a u U) (h : ∀ i, normV (u i) = 1) : normV U = 1 :=
  tendsto_nhds_unique hu.norm (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).symm))

theorem pair_compact (hu : ∀ i, gradeV a (u i)) (hv : ∀ i, gradeV b (v i))
    (hi : ∀ i, isometry (u i)) (hn : ∀ i, normV (v i) = 1) :
    ∃ (φ : ℕ → ℕ) (U V : Vec n), StrictMono φ ∧
      vlim a (fun i => u (φ i)) U ∧ vlim b (fun i => v (φ i)) V := by
  obtain ⟨ψ,U,hψ,hU⟩ := isometry_compact hu hi
  obtain ⟨φ,V,hφ,hV⟩ := normV_compact zero_lt_one (u := v ∘ ψ)
    (fun i => hv _) (fun i => (hn _).le)
  exact ⟨ψ ∘ φ,U,V,hψ.comp hφ,hU.along hφ,hV⟩

namespace Centered
variable {d : Size} {q : ℝ} {x : ℕ → Sample (layout d)} {U G : Vec (layout d).n}

theorem normal.mu_limit (h : normal d q x)
    (hu : vlim (layout d).h (fun i => covector (layout d) q (x i)) U)
    (hg : vlim (layout d).dG (fun i => (x i).rows.G) G) :
    ∃ a, Tendsto (fun i => μ (layout d) q (x i)) atTop (𝓝 a) := by
  let s := layout d
  let r := d.L-d.e+s.g
  let t := applyV U (step q G s.g)
  have ht : Tendsto (fun i => (x i).β) atTop (𝓝 (t.coeff r)) := by
    apply ((hu.apply (hg.dilate (tendsto_const_nhds (x := q^s.g)))).coeffs r).congr'
    refine Eventually.of_forall fun i => ?_
    change (applyV _ (step q (x i).rows.G s.g)).coeff _ = _
    rw [(h.1.1 i).W,mul_assoc,coeff_C_mul,coeff_X_pow_mul,(h.2 i).2.2.2,mul_one]
  exact ⟨_,ht.div_const _⟩

theorem firstExtraction : FirstExtraction := by
  intro d hd hc q hq h
  obtain ⟨x,hx⟩ := centerNormalization d hd hc q hq h
  obtain ⟨φ,U,G,hφ,hu,hg⟩ := pair_compact (fun i => (hx.1.1 i).Ugrade (valid hd))
    (fun i => (hx.1.1 i).1.2.1) (fun i => (hx.2 i).1) (fun i => (hx.2 i).2.1)
  have hn := hx.along hφ.tendsto_atTop
  obtain ⟨a,ha⟩ := hn.mu_limit hu hg
  exact ⟨U,G,a,_,hn,hu,hg,ha⟩

theorem First.grades {a : ℝ} (h : First d q U G a) :
    gradeV (layout d).h U ∧ gradeV (layout d).dG G ∧ isometry U ∧ normV G = 1 := by
  obtain ⟨x,hx,hu,hg,_⟩ := h
  exact ⟨hu.grade,hg.grade,hu.isometry (fun i => (hx.2 i).1),hg.unit (fun i => (hx.2 i).2.1)⟩

end Centered
end CriticalFeedback.Dilation
