module

public import Solution.RootProfile

/-! # Polynomial parametrization with the leading coefficients fixed to one -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

@[expose] def filled {R : Type} [CommRing R] {g : ℕ} (b : Fin g → R) :=
  (∑ i, C (b i)*X^i.val) + X^g

theorem filled_monic {c : CPoly} {g : ℕ} (hc : c.Monic) (hg : c.natDegree = g) :
    filled (fun i : Fin g => c.coeff i.val) = c := by
  have h := c.as_sum_range_C_mul_X_pow' (show c.natDegree < g+1 by omega)
  rw [sum_range_succ,← Fin.sum_univ_eq_sum_range,show c.coeff g = 1 by
    rw [← hg,hc.coeff_natDegree],map_one,one_mul] at h
  exact h.symm

namespace RootProfile
variable (a : ℕ) (e : Grades) (s : RootProfile)

abbrev Coord (a : ℕ) (e : Grades) (s : RootProfile) := Fin s.q ⊕ Fin e.g ⊕
  Fin (40*d a+1-(e.g+s.h))

@[expose] def reps (x : Coord a e s → ℂ) (i : Fin s.q) := x (.inl i)
@[expose] def cp (x : Coord a e s → ℂ) : CPoly := filled (fun i : Fin e.g => x (.inr (.inl i)))
@[expose] def quotient (x : Coord a e s → ℂ) : CPoly :=
  Hsharp (cp a e s x) (s.Dp (reps a e s x)) /ₘ s.Up (reps a e s x)

@[expose] def param (x : Coord a e s → ℂ) : Moments ℂ a :=
  fun i => recoverCoord (n := 40*d a+1) (e.g+2*e.gap-s.h) (e.g+s.h)
    (quotient a e s x) (fun j => x (.inr (.inr j))) (40*d a+1) i.val

theorem quotient_poly (i : ℕ) : IsPoly (fun x => (quotient a e s x).coeff i) := by
  let α : Fin s.q → MvPolynomial (Coord a e s) ℂ := fun i => MvPolynomial.X (.inl i)
  let c : Polynomial (MvPolynomial (Coord a e s) ℂ) :=
    filled (fun i : Fin e.g => MvPolynomial.X (.inr (.inl i)))
  let H := c*s.Dp α*(s.Dp α).comp (-X)
  refine ⟨(H /ₘ s.Up α).coeff i, fun x => ?_⟩
  rw [← coeff_map,map_divByMonic _ (show (s.Up α).Monic from grouped_monic _ _ _ _)]
  simp only [H,c,α,quotient,cp,Hsharp,Dp,Up,grouped,filled,reps,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_neg,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_prod,
    Polynomial.map_comp,Polynomial.map_sum,MvPolynomial.eval_X]

theorem param_poly (i : Fin (40*d a+1)) : IsPoly (fun x => param a e s x i) :=
  recover_poly (n := 40*d a+1) (k := e.g+s.h) (d := e.g+2*e.gap-s.h)
    (W := quotient a e s) (b := fun x j => x (.inr (.inr j))) (quotient_poly a e s)
    (fun _ => IsPoly.coord _) _ _

theorem coord_card : Fintype.card (Coord a e s) = s.q + (e.g + (40*d a+1-(e.g+s.h))) := by
  simp [Coord]

variable {a e s} {M : Moments ℂ a} {x : Fin s.q → ℂ} {c : CPoly}

theorem covers.monic (hc : s.covers a e M x c D) : (Hsharp c D).Monic := by
  obtain ⟨hc',hd,hs,_⟩ := hc
  apply (hc'.mul hd).mul
  have he : Even D.natDegree := by rw [hs.2.2.1,Grades.gap,Nat.even_iff];omega
  rw [Monic,leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X,he.neg_one_pow,
    hd.leadingCoeff,mul_one]

theorem covers.lift (hc : s.covers a e M x c D) (ha : 1 ≤ a) (hg : e.ok a) :
    ∃ z : Coord a e s → ℂ, reps a e s z = x ∧ param a e s z = M := by
  have hmo := hc.monic
  have hh := hc.bounds.2
  obtain ⟨hc',hd,hs,_,hp,_,hu,hp'⟩ := hc
  let U := s.Up x
  have hU : U.Monic := grouped_monic _ _ _ _
  have hu' : U.natDegree = s.h := grouped_degree _ _ _ _
  have hdiv : U ∣ Hsharp c D := by rw [Hsharp,mul_assoc];exact dvd_mul_of_dvd_right hu _
  obtain ⟨V,hV⟩ := hdiv
  have hv := hU.of_mul_monic_left (hV ▸ hmo : (U*V).Monic)
  have hn : V.natDegree = e.g+2*e.gap-s.h := by
    have ht := sharp_degree hc'.ne_zero hd.ne_zero
    rw [hV,natDegree_mul hU.ne_zero hv.ne_zero,hu',hs.2.1,hs.2.2.1] at ht
    omega
  have hk : e.g+2*e.gap-s.h + (e.g+s.h) ≤ 40*d a+1 := by
    have h1 := hg.basis_bounds ha
    have h2 := hg.mom ha
    omega
  have ht : ∀ i < e.g+s.h, applyMom a M (X^i*V) = 0 := by
    rw [← hu']
    apply consecutive_moments hU.ne_zero
    · rw [← hV];exact hp'
    rw [← hV];exact hs.2.2.2.2.1
  let z : Coord a e s → ℂ := Sum.elim x (Sum.elim (fun i => c.coeff i.val)
    (freeCoord M (e.g+2*e.gap-s.h) (e.g+s.h)))
  have hz : reps a e s z = x := rfl
  have hy : quotient a e s z = V := by
    have hz' : cp a e s z = c := filled_monic hc' hs.2.1
    rw [quotient,hz,hz',← show D = s.Dp x from hp.2.2,hV]
    exact mul_divByMonic_cancel_left V hU
  refine ⟨z,hz,funext fun i => ?_⟩
  rw [param,hy]
  exact (recover_correct hv hn hk ht _ _ i.isLt i.isLt).trans (readCoord_at M i)

end RootProfile

end CriticalFeedback.Reflection
