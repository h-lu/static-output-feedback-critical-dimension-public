module

public import Solution.ShiftMoments

/-! # Full rank of the combined moment and polynomial remainder tests -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {F : Type} [Field F] {N : Moments F a} {U V : Polynomial F}

@[expose] def starMap (a : ℕ) (p : Polynomial F) : Moments F a →ₗ[F] Polynomial F where
  toFun N := piStar a N p
  map_add' u v := by
    ext
    rw [coeff_add,piStar_coeff,piStar_coeff,piStar_coeff]
    exact (congrArg Neg.neg (map_add (momentRow a _) u v)).trans (neg_add ..)
  map_smul' c v := by
    ext i
    rw [smul_eq_C_mul,coeff_C_mul,piStar_coeff,piStar_coeff]
    change _ = c • (-applyMom a v (coeffTail p i))
    exact (congrArg Neg.neg (map_smul (momentRow a _) c v)).trans (smul_neg _ _).symm

@[expose] def testsMap (a g : ℕ) (H U : CPoly) :
    Moments ℂ a →ₗ[ℂ] (Fin g → ℂ) × (Fin U.natDegree → ℂ) :=
  (shiftMap a g H).prod (LinearMap.pi fun i => (lcoeff ℂ i.val).comp
    ((modByMonicHom U).comp (starMap a H)))

theorem tests_kernel {g : ℕ} {U V : CPoly} (hu : U.Monic) :
    LinearMap.ker (testsMap a g (U*V) U) ≤ LinearMap.ker (shiftMap a (g+U.natDegree) V) := by
  intro N hN
  change Tests a g U.natDegree (U*V) U N = 0 at hN
  have hd : U ∣ piStar a N (U*V) := by
    rw [← modByMonic_eq_zero_iff_dvd hu]
    by_cases he : U = 1
    · rw [he,modByMonic_one]
    ext i
    rw [coeff_zero]
    by_cases hi : i < U.natDegree
    · exact congrFun (congrArg Prod.snd hN) ⟨i,hi⟩
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hu he).trans_le (le_of_not_gt hi))
  apply LinearMap.mem_ker.mpr
  funext i
  exact consecutive_moments (g := g) hu.ne_zero hd
    (fun k hk => congrFun (congrArg Prod.fst hN) ⟨k,hk⟩) i.val i.isLt

theorem tests_surj {g : ℕ} {U V : CPoly} (hu : U.Monic) (hv : V ≠ 0)
    (hd : g+(U*V).natDegree ≤ 40*d a+1) : Function.Surjective (testsMap a g (U*V) U) := by
  let f := testsMap a g (U*V) U
  let r := shiftMap a (g+U.natDegree) V
  rw [natDegree_mul hu.ne_zero hv,← add_assoc] at hd
  have hr : r.range = ⊤ := LinearMap.range_eq_top.mpr (shift_surj hv hd)
  have hs := r.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_pi,Fintype.card_fin] at hs
  have ht := f.finrank_range_add_finrank_ker
  have hk : Module.finrank ℂ f.ker ≤ Module.finrank ℂ r.ker :=
    Submodule.finrank_mono (tests_kernel hu)
  change Function.Surjective f
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]
  omega

theorem sharp_degree {c D : Polynomial F} (hc : c ≠ 0) (hd : D ≠ 0) :
    (Hsharp c D).natDegree = c.natDegree + 2*D.natDegree := by
  have hn : D.comp (-X) ≠ 0 := fun h => hd (by rw [← comp_neg_X_comp_neg_X D,h,zero_comp])
  rw [Hsharp,natDegree_mul (mul_ne_zero hc hd) hn,natDegree_mul hc hd,natDegree_comp,
    natDegree_neg,natDegree_X]
  omega

theorem independentConditions : IndependentConditions := by
  intro a e c D U ha hg hc hc' hd hd' hu hu'
  have hb := hg.basis_bounds ha
  have hm := hg.mom ha
  obtain ⟨V,hV⟩ := hu'
  have hn : D.comp (-X) ≠ 0 := fun h => hd.ne_zero (by rw [← comp_neg_X_comp_neg_X D,h,zero_comp])
  have ht : V ≠ 0 := right_ne_zero_of_mul (show U*V ≠ 0 by
    rw [← hV,Hsharp];exact mul_ne_zero (mul_ne_zero hc.ne_zero hd.ne_zero) hn)
  rw [hV]
  change Function.Surjective (testsMap a e.g (U*V) U)
  apply tests_surj hu ht
  rw [← hV,sharp_degree hc.ne_zero hd.ne_zero,hc',hd']
  omega

end CriticalFeedback.Reflection
