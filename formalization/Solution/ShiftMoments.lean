module

public import Solution.PiStarProduct

/-! # Consecutive moment constraints from a common divisor -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {F : Type} [Field F] {N : Moments F a} {U V : Polynomial F}

theorem moment_lead {n : ℕ} {p : Polynomial F} (hp : p.natDegree ≤ n)
    (hn : p.coeff n ≠ 0) (ht : ∀ i < n, applyMom a N (X^i*V) = 0)
    (hz : applyMom a N (p*V) = 0) : applyMom a N (X^n*V) = 0 := by
  change momMap a N (p*V) = 0 at hz
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),sum_mul,map_sum,
    sum_range_succ,sum_eq_zero (f := fun i => momMap a N (C (p.coeff i)*X^i*V))
      (fun i hi => by
        rw [mul_assoc]
        exact (mom_scale a N _ _).trans (by rw [ht i (mem_range.mp hi),mul_zero])),zero_add,
    mul_assoc] at hz
  exact (mul_eq_zero.mp ((mom_scale a N (p.coeff n) (X^n*V)).symm.trans hz)).resolve_left hn

theorem consecutive_moments {g : ℕ} (hu : U ≠ 0) (hd : U ∣ piStar a N (U*V))
    (hm : ∀ i < g, applyMom a N (X^i*(U*V)) = 0) :
    ∀ i < g+U.natDegree, applyMom a N (X^i*V) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hh (k) (hk : k < i) := ih k hk (hk.trans hi)
    by_cases h : i < U.natDegree
    · let k := U.natDegree-1-i
      have h₀ := piStar_product_coeff a N U V k
      rw [← piStar_cancel hd,sub_self,coeff_zero,eq_neg_iff_add_eq_zero,zero_add] at h₀
      apply moment_lead ((tail_degree U k).trans (by unfold k;omega)) _ hh h₀
      rw [coeff_tail,show i+k+1 = U.natDegree by unfold k;omega,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hu
    have h₀ := hm (i-U.natDegree) (by omega)
    rw [← mul_assoc] at h₀
    apply moment_lead (natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)) _ hh h₀
    rw [coeff_X_pow_mul',ite_eq_left (by omega),show i-(i-U.natDegree)=U.natDegree by omega,
      coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hu

@[expose] def momentRow (a : ℕ) (p : Polynomial F) : Moments F a →ₗ[F] F where
  toFun N := applyMom a N p
  map_add' u v := by simp [applyMom,add_mul,sum_add_distrib]
  map_smul' t v := by simp [applyMom,mul_sum,mul_assoc]

@[expose] def shiftMap (a k : ℕ) (V : Polynomial F) : Moments F a →ₗ[F] Fin k → F :=
  LinearMap.pi fun i => momentRow a (X^i.val*V)

theorem mom_represent (f : Polynomial F →ₗ[F] F) {p : Polynomial F} (h : p.natDegree ≤ 40*d a) :
    applyMom a (fun i => f (X^i.val)) p = f p := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range,
    map_sum]
  exact sum_congr rfl fun i _ => by rw [← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]

theorem shift_surj {k : ℕ} (hv : V ≠ 0) (hk : k+V.natDegree ≤ 40*d a+1) :
    Function.Surjective (shiftMap a k V) := by
  let f := LinearMap.mulRight F V
  have hf : Function.Injective f := fun _ _ h => mul_right_cancel₀ hv h
  obtain ⟨R,hR⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro c
  let L : Polynomial F →ₗ[F] F := ∑ j : Fin k, c j • lcoeff F j.val
  refine ⟨fun i => (L.comp R) (X^i.val),?_⟩
  funext j
  change applyMom a (fun i => (L.comp R) (X^i.val)) (X^j.val*V) = c j
  rw [mom_represent _ (natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)),
    LinearMap.comp_apply,show R (X^j.val*V) = X^j.val from DFunLike.congr_fun hR _]
  simp [L,coeff_X_pow,Fin.val_inj]

end CriticalFeedback.Reflection
