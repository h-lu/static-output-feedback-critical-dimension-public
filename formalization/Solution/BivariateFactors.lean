module

public import Solution.CenterNormalization

/-! # Factors along distinct dilation lines and the two separate grades -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {n g d : ℕ} {q : ℝ} {h : ℤ} {F A : Polynomial RPoly} {U G : Vec n}

theorem phi_coeff (U G : Vec n) (j : ℕ) :
    (phi2 U G).coeff j = applyV U (constV (vCoeff G j)) := by
  simp only [phi2,finsetSum_coeff,coeff_C_mul,coeff_map,applyV,constV,vCoeff,Function.comp_apply]

theorem phi_eval (U G : Vec n) (p : RPoly) :
    (phi2 U G).eval p = applyV U (fun i => (G i).comp p) := by
  simp only [phi2,eval_finsetSum,eval_mul,eval_C,eval_map,applyV,Polynomial.comp]

theorem phi_dilate (U G : Vec n) (q : ℝ) (j : ℕ) :
    (phi2 U G).eval (C (q^j)*X) = applyV U (step q G j) := phi_eval _ _ _

theorem phi_grade (hu : gradeV h U) (G : Vec n) (j : ℕ) :
    grade h ((phi2 U G).coeff j) := by
  rw [phi_coeff]
  simpa using hu.apply (grade_constV (vCoeff G j))

theorem phi_degree (U : Vec n) (hg : gradeV d G) :
    (phi2 U G).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (gradeV_nat.mp hg i))

theorem factors_succ (g : ℕ) (q : ℝ) :
    factors (g+1) q = factors g q * (X-C (C (q^g)*X)) := prod_range_succ _ _

theorem factors_monic (g : ℕ) (q : ℝ) : (factors g q).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem factors_degree (g : ℕ) (q : ℝ) : (factors g q).natDegree = g := by
  rw [factors,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C]
  simp

theorem factors_eval (g : ℕ) (q a : ℝ) :
    (factors g q).eval (C a * X) = C (∏ j ∈ range g, (a-q^j)) * X^g := by
  simp only [factors,eval_prod,eval_sub,eval_X,eval_C,← sub_mul,prod_mul_distrib,
    prod_const,card_range,map_prod,map_sub]

theorem factors_ne (hq : validQ q) (g : ℕ) : ∏ j ∈ range g, (q^g-q^j) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr fun he =>
    (mem_range.mp hj).ne (hq.powers he).symm

theorem factors_dvd (hq : validQ q) (hz : ∀ j < g, F.eval (C (q^j)*X) = 0) :
    factors g q ∣ F := by
  induction g with
  | zero => simp [factors]
  | succ g ih =>
    obtain ⟨A,hA⟩ := ih (fun j h => hz j (by omega))
    have he := hz g (by omega)
    rw [hA,eval_mul,factors_eval] at he
    have hn := mul_ne_zero (C_ne_zero.mpr (factors_ne hq g)) (pow_ne_zero g X_ne_zero)
    rw [factors_succ,hA]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ((mul_eq_zero.mp he).resolve_left hn))

theorem remove_factor_grade (hq : q ≠ 0)
    (ha : ∀ j, grade h (((X-C (C q*X))*A).coeff j)) (j : ℕ) :
    grade (h-1) (A.coeff j) := by
  have step (p : RPoly) (hp : grade h (C q*X*p)) : grade (h-1) p := by
    rw [mul_assoc] at hp
    have he := hp.unscale hq
    rw [← pow_one (X : RPoly)] at he
    exact he.strip
  apply step
  induction j with
  | zero =>
    have hh := ha 0
    rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub] at hh
    simpa using hh.scale (-1)
  | succ j ih =>
    have hh := ha (j+1)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at hh
    have hpre := (step _ ih).mono (by omega : h-1 ≤ h)
    simpa using hpre.sub hh

theorem factors_grade (hq : validQ q) (ha : ∀ j, grade h ((factors g q*A).coeff j)) :
    ∀ j, grade (h-g) (A.coeff j) := by
  induction g generalizing A with
  | zero => simpa [factors] using ha
  | succ g ih =>
    simp only [factors_succ,mul_assoc] at ha
    have ht := remove_factor_grade (pow_ne_zero g hq.ne) (ih ha)
    rw [show h-↑(g+1:ℕ) = h-g-1 by omega]
    exact ht

theorem factors_quot_grade {m : ℕ} (hA : F = factors g q * A) (hF : F.natDegree ≤ g+m) :
    A.natDegree ≤ m := by
  by_cases he : A = 0
  · simp [he]
  rw [hA,natDegree_mul (factors_monic _ _).ne_zero he,factors_degree] at hF
  omega

end CriticalFeedback.Dilation.Centered
