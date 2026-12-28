module

public import Solution.LeadingPair
public import Support.Charts

/-! # Bézout coefficients and the degree of a primitive quotient row -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a b : ℕ} {P U : Row} {lam : ℝ} {c : RPoly}

theorem indexArithmetic : IndexArithmetic := by
  intro a e ha he
  obtain ⟨hb,he,hj⟩ := he
  unfold Grades.R Grades.M Grades.s₀ Grades.p₀ Grades.gap K₀ r L
  unfold d at *
  omega

theorem bezout_row (hp : Primitive P) : ∃ U : Row, dot P U = 1 := by
  classical
  let g := EuclideanDomain.gcd (P 0) (P 1)
  have h : IsUnit (EuclideanDomain.gcd g (P 2)) := hp _ (by
    intro i
    fin_cases i
    · exact (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
    · exact (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
    exact EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨q,hq⟩ := h.dvd (a := 1)
  let t := EuclideanDomain.gcdA g (P 2) * q
  refine ⟨![EuclideanDomain.gcdA (P 0) (P 1) * t,EuclideanDomain.gcdB (P 0) (P 1) * t,
    EuclideanDomain.gcdB g (P 2)*q],?_⟩
  rw [dot_three,hq,EuclideanDomain.gcd_eq_gcd_ab,add_mul]
  change P 0 * (_ * t) + P 1 * (_ * t) + P 2 * (_ * q) = _
  rw [← mul_assoc,← mul_assoc (P 1),← add_mul,← EuclideanDomain.gcd_eq_gcd_ab,
    ← mul_assoc (P 2),mul_assoc g]

theorem dil_degree_eq (hl : lam ≠ 0) (p : RPoly) : (dilate lam p).natDegree = p.natDegree := by
  rw [dilate,natDegree_comp,natDegree_C_mul hl,natDegree_X,mul_one]

theorem move_scaleV (lam : ℝ) (c : RPoly) (U : Row) :
    moveRow lam (scaleV c U) = scaleV (dilate lam c) (moveRow lam U) :=
  funext fun _ => map_mul (dilHom lam) _ _

theorem dot_scaleV (c : RPoly) (U P : Row) : dot (scaleV c U) P = c * dot U P :=
  scaleV_applyV U P c

theorem quotient_row_degree (hp : P ≠ 0) (hb : rowBound b P)
    (hc : c ≠ 0) (he : P = scaleV c U) :
    ∃ g, c.natDegree ≤ g ∧ rowBound (b-g) U ∧ ∃ i, (U i).natDegree + g = b := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hp
  have hh (i : Fin 3) : c.natDegree + (U i).natDegree ≤ b := by
    have h : (c*U i).natDegree ≤ b := (show rowBound b (scaleV c U) from he ▸ hb) i
    by_cases hi : U i = 0
    · have ht : c.natDegree ≤ (P k).natDegree :=
        natDegree_le_of_dvd (by rw [he]; exact dvd_mul_right _ _) hk
      rw [hi,natDegree_zero,add_zero]
      exact ht.trans (hb k)
    exact (natDegree_mul hc hi).symm.le.trans h
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (U i).natDegree) univ_nonempty
  have := hh j
  exact ⟨b-(U j).natDegree,by omega,fun i => (hj i (mem_univ _)).trans (by omega),j,by omega⟩

end CriticalFeedback.Reflection
