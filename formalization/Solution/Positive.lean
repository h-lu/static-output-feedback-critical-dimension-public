module

public import Solution.Recursion
public import Solution.Parity
public import Solution.Plant

/-! Proposition 2.5 and the positive clause of Theorem 1.1. -/

public section
noncomputable section
open Matrix Topology

namespace CriticalFeedback
namespace Degree
variable {m N k : ℕ}

theorem General.real_open {P : Forms ℂ m N k → Prop} (h : General P) :
    ∃ G : Set (Forms ℝ m N k), IsOpen G ∧ Dense G ∧ ∀ H ∈ G, P (complexForms H) := by
  obtain ⟨D,hd,he⟩ := h
  let G := {H : Forms ℝ m N k | MvPolynomial.eval (FormCoord (complexForms H)) D ≠ 0}
  refine ⟨G,?_,?_,fun H hh => he _ hh⟩
  · have hc : Continuous (fun H : Forms ℝ m N k => FormCoord (complexForms H)) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply_apply i.1 i.2)
    exact isOpen_ne_fun ((MvPolynomial.continuous_eval D).comp hc) continuous_const
  · have hs : Function.Surjective (Function.curry :
        (FormIndex m N k → ℝ) → Forms ℝ m N k) := fun H => ⟨Function.uncurry H,rfl⟩
    apply (hs.denseRange.dense_image continuous_curry_forms (real_nonzero hd)).mono
    rintro H ⟨x,hx,rfl⟩
    exact hx

theorem approximation : Approximation := by
  intro m p hm hp
  obtain ⟨G,ho,hd,hg⟩ := (intersectionNumber m p hm hp).real_open
  refine ⟨⟨G,ho,hd,fun H hh => (hg H hh).2⟩,closed_sections,?_⟩
  intro hodd H
  have hsub : G ⊆ {K | (sections K).Nonempty} := by
    intro K hk
    obtain ⟨-,hf,he⟩ := hg K hk
    exact odd_sections K hf (he.symm ▸ hodd)
  have hne : (sections H).Nonempty := closure_minimal hsub closed_sections (hd H)
  obtain ⟨_,Y,hy,-,hz⟩ := hne
  obtain ⟨D,hd,hY⟩ := normalize_real hy
  exact ⟨_,hY,by rw [equations_mul, hz, smul_zero]⟩

theorem oddAssignment : OddAssignment := by
  intro m p hm hp hodd
  obtain ⟨-,-,ho,hd⟩ := exceptionalProjection m p hm hp
  refine ⟨ho,hd,?_⟩
  intro S hs T ht hdeg
  obtain ⟨H,hH⟩ := target_equations S T ht hdeg
  obtain ⟨Y,hy,he⟩ := (approximation m p hm hp).2.2 hodd H
  exact ⟨_,(exact_of_good hs (stiefel_frame hy) ((hH Y).2.mp he)).2⟩

end Degree

theorem positive_assignment {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h : min m p = 1 ∨ (min m p = 2 ∧ ∃ k : ℕ, max m p + 1 = 2 ^ k)) :
    Assignment m p :=
  ⟨Degree.good m p,Degree.oddAssignment m p hm hp ((Degree.parity m p hm hp).mpr h)⟩

theorem positive_density {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h : min m p = 1 ∨ (min m p = 2 ∧ ∃ k : ℕ, max m p + 1 = 2 ^ k)) :
    Dense (stabilizable m p hm hp) :=
  ((densityConsequences m p hm hp).1 (positive_assignment hm hp h)).1

end CriticalFeedback
