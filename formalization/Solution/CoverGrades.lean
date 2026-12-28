module

public import Solution.CoverSelection

/-! # Both ends of the support after clearing the double cover -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {H : Generators d.m} (q c ε : ℝ)

@[expose] def indexGap (d : Size) (z : Selection d.m) : ℤ := (firstCount z:ℤ) - d.a
@[expose] def orderExcess (d : Size) (z : Selection d.m) : ℤ :=
  ((∑ i, orders z i : ℕ):ℤ) - ν (firstCount z) (d.m-firstCount z)
@[expose] def upperGrade (d : Size) (z : Selection d.m) : ℤ :=
  (d.n:ℤ) - indexGap d z * (2*indexGap d z-d.e) - 2*corrections z
@[expose] def lowerGrade (d : Size) (z : Selection d.m) : ℤ :=
  (2*indexGap d z-d.e)*(indexGap d z-1)
@[expose] def middleGrade (d : Size) (z : Selection d.m) : ℤ :=
  gradeBound d (indexGap d z) (orderExcess d z) + corrections z

theorem weighted_grade (hd : d.valid) (hf : gradeV d.D H.F) (hg : gradeV d.dG H.G)
    (z : Selection d.m) : grade (middleGrade d z) (weighted q c ε H z) := by
  have h := selected_grade q c ε hd hf hg (takes z) (orders z) (front_count z) (back_count z)
  have hp : grade (corrections z) ((X:RPoly)^corrections z) := grade_nat.mpr (natDegree_X_pow _).le
  rw [weighted,middleGrade,add_comm]
  simpa only [zero_add,indexGap,orderExcess] using ((grade.const (factorTotal z)).mul hp).mul h

theorem sides (hd : d.valid) (z : Selection d.m) :
    0 ≤ lowerGrade d z ∧ upperGrade d z ≤ d.n ∧
    (weightDegree d z : ℤ) - middleGrade d z ≥ lowerGrade d z ∧
    (weightDegree d z : ℤ) + middleGrade d z ≤ upperGrade d z ∧
    ((weightDegree d z : ℤ) + middleGrade d z = d.n → z = topSelection d) := by
  let x := indexGap d z
  have he : (d.e:ℤ) ≤ 1 := by exact_mod_cast hd.2.2.1
  have hmin : 2 * (corrections z:ℤ) ≤ orderExcess d z := by
    have := orders_bound z
    unfold orderExcess
    omega
  have hw : (weightDegree d z:ℤ) = d.L + (d.e:ℤ) - x - corrections z := by
    have := shift_total z
    have := (dimensions d hd).2.2.2.2.1
    unfold weightDegree
    unfold x indexGap
    unfold Size.m at *
    omega
  have hb : (weightDegree d z:ℤ) - middleGrade d z =
      lowerGrade d z + (orderExcess d z-2*corrections z) := by
    rw [hw,middleGrade,gradeBound,lowerGrade]
    unfold x
    ring
  have ht : (weightDegree d z:ℤ) + middleGrade d z =
      upperGrade d z - (orderExcess d z-2*corrections z) := by
    rw [hw,middleGrade,gradeBound,upperGrade,hd.n_eq]
    push_cast
    unfold x
    ring
  have hp : 0 ≤ lowerGrade d z := by
    unfold lowerGrade
    by_cases hx : indexGap d z ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have hx : 0 ≤ x*(2*x-d.e) := by
    by_cases h : x ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) h |>.trans_eq (mul_comm _ _)
    exact mul_nonneg (by omega) (by omega)
  unfold x at hx
  unfold upperGrade at *
  refine ⟨hp,by omega,by omega,by omega,?_⟩
  intro heq
  have hz : indexGap d z = 0 := by
    by_contra hn
    have hpos : 0 < indexGap d z * (2*indexGap d z-d.e) := by
      rcases lt_or_gt_of_ne hn with h|h
      · exact mul_pos_of_neg_of_neg h (by omega)
      exact mul_pos h (by omega)
    omega
  unfold indexGap at hz
  have hk : firstCount z = d.a := by omega
  have hg : orderExcess d z = 0 := by omega
  unfold orderExcess at hg
  rw [hk] at hg
  exact orders_min z hk (by omega)

@[expose] def termPoly (d : Size) (q c ε : ℝ) (H : Generators d.m) (z : Selection d.m) :=
  cleared (weightDegree d z) (weighted q c ε H z)

theorem term_estimates (hd : d.valid) (hf : gradeV d.D H.F) (hg : gradeV d.dG H.G)
    (z : Selection d.m) :
    embed (termPoly d q c ε H z) = summand d q c ε H z ∧
    grade (upperGrade d z) (termPoly d q c ε H z) ∧
    (∀ i : ℕ, (i:ℤ) < lowerGrade d z → (termPoly d q c ε H z).coeff i = 0) ∧
    (z ≠ topSelection d → (termPoly d q c ε H z).coeff d.n = 0) := by
  obtain ⟨hm,hp,hl,hu,he⟩ := sides hd z
  have h := weighted_grade q c ε hd hf hg z
  obtain ⟨h₁,h₂⟩ := cleared_range (b := weightDegree d z) h
  refine ⟨?_,h₁.mono hu,fun i hi => h₂ i (by omega),?_⟩
  · rw [summand_factored,termPoly,cleared_embed]
    exact grade_nat.mp (h.mono (by omega))
  · intro hn
    have hne := mt he hn
    rcases h₁ with h|h
    · rw [termPoly,h,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by unfold termPoly;omega)

theorem grades : Grades := by
  intro d hd q c ε H hf hg
  refine ⟨fun _ _ I J h => list_grade hd q c ε H hf hg I J h,∑ z, termPoly d q c ε H z,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro z _
    exact grade_nat.mp ((term_estimates q c ε hd hf hg z).2.1.mono (sides hd z).2.1)
  · rw [response_expansion,map_sum]
    exact Finset.sum_congr rfl fun z _ => (term_estimates q c ε hd hf hg z).1.symm

end CriticalFeedback.Dilation

