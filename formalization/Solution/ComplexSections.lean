module

public import Solution.PolynomialSections

/-!
# Full span of the minors

Positive intersection number and compactness give a solution of every complex
section. A relation among the coefficient rows would reduce the base-point
equations to such a section by deleting one row.
-/

public section
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback.Bridge
open Degree
variable {m p n N : ℕ}

theorem complex_section (hm : 0 < m) (hp : 0 < p) (H : Forms ℂ m (m+p) (m*p)) :
    (sections H).Nonempty := by
  obtain ⟨D,hd,hD⟩ := intersectionNumber m p hm hp
  refine closure_minimal ?_ closed_sections (dense_forms hd H)
  intro G hg
  apply Set.nonempty_of_ncard_ne_zero
  rw [(hD G hg).2.2]
  exact (count_pos _ _).ne'

theorem coefficient_independence (hm : 0 < m) (hp : 0 < p)
    {V : Mat RPoly m (m+p)} (hd : minorsLE (m*p) V) (hb : BaseFree (complexRows V))
    (a : Fin (m*p+1) → ℝ)
    (ha : ∀ I, ∑ j, a j * (minor V I).coeff j.val = 0) : a = 0 := by
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let W := complexRows V
  have hW (I) : minor W I = (minor V I).map Complex.ofRealHom :=
    minor_map _ _ (mapRingHom Complex.ofRealHom)
  have hdeg : minorsLE (m*p) W := by
    intro I
    rw [hW]
    exact natDegree_map_le.trans (hd I)
  let H : Forms ℂ m (m+p) (m*p) := fun i I => (minor W I.val).coeff (j.succAbove i).val
  obtain ⟨_,Y,hy,_,he⟩ := complex_section hm hp H
  have hz (l : Fin (m*p+1)) (hl : l ≠ j) : (planeDet W Y).coeff l.val = 0 := by
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hl
    rw [plane_coeff]
    exact congrFun he i
  have hall : ∑ l : Fin (m*p+1), (a l : ℂ) * (planeDet W Y).coeff l.val = 0 := by
    simp only [plane_coeff, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [← Finset.sum_mul]
    suffices ∑ l, (a l : ℂ) * (minor W I.val).coeff l.val = 0 by rw [this, zero_mul]
    simpa only [hW, coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_zero] using congrArg Complex.ofReal (ha I.val)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun l _ hl => by rw [hz _ hl, mul_zero])] at hall
  have hj' : (a j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
  apply hb Y hy
  apply (ext_iff_natDegree_le (plane_degree W hdeg Y) (natDegree_zero.trans_le (Nat.zero_le _))).mpr
  intro k hk
  rw [coeff_zero]
  let l : Fin (m*p+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  change (planeDet W Y).coeff l.val = 0
  by_cases h : l = j
  · rw [h]
    exact (mul_eq_zero.mp hall).resolve_left hj'
  exact hz l h

theorem minors_span (hm : 0 < m) (hp : 0 < p)
    {V : Mat RPoly m (m+p)} (hd : minorsLE (m*p) V) (hb : BaseFree (complexRows V))
    (f : RPoly) (hf : f.natDegree ≤ m*p) :
    ∃ u : (Fin m → Fin (m+p)) → ℝ, (∑ I, C (u I) * minor V I) = f := by
  let A : Matrix (Fin (m*p+1)) (Fin m → Fin (m+p)) ℝ :=
    Matrix.of fun j I => (minor V I).coeff j.val
  have hi : Function.Injective Aᵀ.toLin' := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => coefficient_independence hm hp hd hb a ?_
    intro I
    change Aᵀ *ᵥ a = 0 at ha
    rw [mulVec_transpose] at ha
    exact congrFun ha I
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have he : Matrix.toLin'.symm g * Aᵀ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, hg, Matrix.toLin'_one]
  have hs : Function.Surjective A.mulVec :=
    mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨(Matrix.toLin'.symm g)ᵀ, by simpa using congrArg Matrix.transpose he⟩
  obtain ⟨u,hu⟩ := hs (fun j => f.coeff j.val)
  refine ⟨u,(ext_iff_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun I _ =>
    (natDegree_C_mul_le _ _).trans (hd I)) hf).mpr ?_⟩
  intro k hk
  simp only [finsetSum_coeff,coeff_C_mul]
  simpa only [mulVec,dotProduct,A,of_apply,mul_comm] using
    congrFun hu ⟨k,Nat.lt_succ_of_le hk⟩

theorem complexSections : ComplexSections := by
  intro m p hm hp
  refine ⟨complex_section hm hp, fun V hd hb => ⟨?_,minors_span hm hp hd hb⟩⟩
  obtain ⟨_,_,_,_,hi,_⟩ := rowReduction m p hm hp V (real_baseFree_of_complex hb) hd
  refine ⟨?_,hd,hi⟩
  intro g hg
  obtain ⟨u,hu⟩ := minors_span hm hp hd hb 1 (by simp)
  apply isUnit_of_dvd_one
  rw [← hu]
  exact Finset.dvd_sum fun I _ => dvd_mul_of_dvd_right (hg I) _

end CriticalFeedback.Bridge
