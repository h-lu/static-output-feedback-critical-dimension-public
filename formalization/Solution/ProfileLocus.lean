module

public import Solution.ProfileMap

/-! # A single nonzero polynomial for the exceptional union at fixed grades -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

namespace RootProfile

@[expose] def confined (a : ℕ) (e : Grades) (s : RootProfile) : Prop :=
  ∃ p : MvPolynomial (Fin (40*d a+1)) ℂ, p ≠ 0 ∧
    ∀ (N : Moments ℂ a) (x : Fin s.q → ℂ) (c D : CPoly), s.covers a e N x c D →
      MvPolynomial.eval N p = 0

variable {s : RootProfile}

theorem confine_reps (ha : 1 ≤ a) (hg : e.ok a)
    (hc : Fintype.card (Coord a e s) ≤ 40*d a+1)
    {f : (Fin s.q → ℂ) → ℂ} (hf : IsPoly f) (hn : ∃ x, f x ≠ 0)
    (ht : ∀ (N : Moments ℂ a) (x : Fin s.q → ℂ) (c D : CPoly), s.covers a e N x c D →
      f x = 0) : confined a e s := by
  let g (z : Coord a e s → ℂ) := f (reps a e s z)
  have hpoly : IsPoly g := hf.comp (d := reps a e s) (fun _ => IsPoly.coord _)
  obtain ⟨x,hx⟩ := hn
  have hne : ∃ z, g z ≠ 0 := ⟨Sum.elim x (fun _ => 0),hx⟩
  obtain ⟨p,hp,he⟩ := IsPoly.hypersurface (param_poly a e s) hpoly hne (by
    rw [Fintype.card_fin];exact hc)
  refine ⟨p,hp,fun N y c D h => ?_⟩
  obtain ⟨z,hy,rfl⟩ := h.lift ha hg
  exact he z (by unfold g;rw [hy];exact ht _ _ _ _ h)

theorem alt_reindex (a : ℕ) (ha : 1 ≤ a) (hg : e.ok a) (hq : q = e.ℓ+1) :
    IsPoly (fun x : Fin q → ℂ => alternant a e (hq ▸ x)) ∧
    ∃ x : Fin q → ℂ, alternant a e (hq ▸ x) ≠ 0 := by
  subst q
  exact ⟨alternant_poly _ _,alternant_exists ha hg⟩

theorem confined_all (ha : 1 ≤ a) (hg : e.ok a) (s : RootProfile) : confined a e s := by
  by_cases ht : ∃ N x c D, s.covers a e N x c D
  · obtain ⟨N,x,c,D,h⟩ := ht
    obtain ⟨hq,hh⟩ := h.bounds
    have h₀ := hg.basis_bounds ha
    have h₁ := hg.mom ha
    rcases hq.eq_or_lt with he|he
    · have hc : Fintype.card (Coord a e s) ≤ 40*d a+1 := by rw [coord_card];omega
      by_cases hb : s.u = s.v
      · obtain ⟨hpoly,hne⟩ := alt_reindex a ha hg (h.bad he.ge hb).1
        exact confine_reps ha hg hc hpoly hne (fun _ _ _ _ hh' => (hh'.bad he.ge hb).2 _)
      exact confine_reps ha hg hc (signed_poly _ _) (signed_nonzero hb)
        (fun _ _ _ _ hh' => hh'.trace)
    obtain ⟨p,hp,hz⟩ := IsPoly.lower (param_poly a e s) (by
      rw [Fintype.card_fin,coord_card];omega)
    refine ⟨p,hp,fun _ _ _ _ h' => ?_⟩
    obtain ⟨z,_,rfl⟩ := h'.lift ha hg
    exact hz z
  exact ⟨1,one_ne_zero,fun N x c D h => (ht ⟨N,x,c,D,h⟩).elim⟩

end RootProfile

theorem exceptional_polynomial (ha : 1 ≤ a) (hg : e.ok a) :
    ∃ p : MvPolynomial (Fin (40*d a+1)) ℂ, p ≠ 0 ∧
      ∀ M ∈ Exceptional a e, MvPolynomial.eval M p = 0 := by
  choose p hp h using fun b : RootProfile.Code e =>
    RootProfile.confined_all ha hg (RootProfile.decode b)
  refine ⟨∏ b, p b,prod_ne_zero_iff.mpr (fun i _ => hp i),fun M hM => ?_⟩
  obtain ⟨b,α,c,D,hc⟩ := RootProfile.cover_exceptional hM
  rw [_root_.map_prod]
  exact prod_eq_zero (mem_univ b) (h b M α c D hc)

end CriticalFeedback.Reflection
