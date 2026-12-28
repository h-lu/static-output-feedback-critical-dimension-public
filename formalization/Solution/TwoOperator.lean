module

public import Solution.TwoRoots
public import Solution.Columns

/-! # Operators on bounded polynomial spaces and the perturbed row -/

public section
noncomputable section
open Polynomial

namespace CriticalFeedback.Two
variable {d ℓ : ℕ} {L M : RPoly → RPoly} {f g T : RPoly}

theorem Operator.zero (h : Operator d L) : L 0 = 0 := by
  simpa using h.2.1 0 0 (by simp) (by simp) 0 0

theorem Operator.add (h : Operator d L) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    L (f+g) = L f + L g := by
  simpa using h.2.1 f g hf hg 1 1

theorem Operator.smul (h : Operator d L) (hf : f.natDegree ≤ d) (a : ℝ) :
    L (C a * f) = C a * L f := by
  simpa using h.2.1 f 0 hf (by simp) a 0

theorem Operator.sum {ι : Type} (h : Operator d L) {s : Finset ι} {u : ι → RPoly}
    (hu : ∀ i ∈ s, (u i).natDegree ≤ d) :
    L (∑ i ∈ s, u i) = ∑ i ∈ s, L (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a s ha ih =>
    have ht (i) (hi : i ∈ s) := hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add (hu a (Finset.mem_insert_self _ _))
        (natDegree_sum_le_of_forall_le _ _ ht), ih ht]

theorem Operator.expand (h : Operator d L) (hf : f.natDegree ≤ d) :
    L f = ∑ i ∈ Finset.range (d+1), C (f.coeff i) * L (X^i) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
  have hX (i) (hi : i ∈ Finset.range (d+1)) : (X^i : RPoly).natDegree ≤ d := by
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [h.sum (fun i hi => (natDegree_C_mul_le _ _).trans (hX i hi))]
  exact Finset.sum_congr rfl fun i hi => h.smul (hX i hi) _

theorem Operator.column_formula {n r : ℕ} (h : Operator d L) (Y : Mat ℝ n r)
    (hn : n ≤ d+1) (j : Fin r) : L (column Y j) = ∑ i, C (Y i j) * L (X ^ i.val) := by
  have hd (i : Fin n) : (X^i.val : RPoly).natDegree ≤ d := by rw [natDegree_X_pow]; omega
  rw [column, h.sum (fun i _ => (natDegree_monomial_le _).trans (by omega))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial,h.smul (hd i)]

theorem derivative_operator (d : ℕ) : Operator d (fun f => derivative f) := by
  refine ⟨fun f hf => (natDegree_derivative_le f).trans (by omega),?_,derivative_one,?_⟩
  · intro f g _ _ a b
    dsimp only
    rw [map_add, derivative_C_mul, derivative_C_mul]
  · intro j hj _
    have hn : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    dsimp only
    rw [derivative_X_pow,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hn),natDegree_X_pow]
    exact ⟨mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ X_ne_zero),rfl⟩

theorem step.operator (h : step d ℓ T M) : Operator (d/2) M := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,_,hm⟩
  · exact derivative_operator _
  · exact hm.1

theorem perturb_power {ε : ℝ} (he : ε ≠ 0) (hm : Operator (d/2) M)
    (j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) :
    perturb ε M (X^j) ≠ 0 ∧ (perturb ε M (X^j)).natDegree = j-1 := by
  have hx (r : ℕ) : (X : RPoly)^(2*r) = sqSub (X^r) := by rw [sqSub_pow,sqSub_X,pow_mul]
  rcases Nat.even_or_odd j with ⟨r,hr⟩|⟨r,hr⟩
  · have hj' : j = 2*r := by omega
    obtain ⟨hn,hdeg⟩ := hm.2.2.2 r (by omega) (by omega)
    have hn' : sqSub (M (X^r)) ≠ 0 := mt sqSub_eq_zero.mp hn
    rw [hj', hx, perturb, evenPart_sqSub, oddPart_sqSub, hm.zero, sqSub_zero, add_zero,
      zero_add,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr he),
      natDegree_X_mul hn',sqSub_degree,hdeg]
    exact ⟨mul_ne_zero (C_ne_zero.mpr he) (mul_ne_zero X_ne_zero hn'),by omega⟩
  · rw [hr,pow_succ',hx,perturb,oddPart_X_sqSub,evenPart_X_sqSub,hm.zero,sqSub_zero,
      mul_zero,zero_add]
    by_cases hzero : r = 0
    · simp [hzero,hm.2.2.1]
    obtain ⟨_,hdeg⟩ := hm.2.2.2 r (by omega) (by omega)
    have hlt : (C ε * sqSub (M (X^r))).natDegree < (sqSub (X^r)).natDegree := by
      rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr he),sqSub_degree,hdeg,
        sqSub_degree,natDegree_X_pow]
      omega
    have h := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [sqSub_degree,natDegree_X_pow] at h
    exact ⟨ne_zero_of_natDegree_gt (show 0 < _ from by rw [h]; omega),by rw [h];omega⟩

theorem perturb_operator {ε : ℝ} (he : ε ≠ 0) (hd : 3 ≤ d) (hm : Operator (d/2) M) :
    Operator d (perturb ε M) := by
  have hb (f : RPoly) (hf : f.natDegree ≤ d) :
      (evenPart f).natDegree ≤ d/2 ∧ (oddPart f).natDegree ≤ d/2 :=
    ⟨(evenPart_degree _).trans (by omega), (oddPart_degree _).trans (by omega)⟩
  refine ⟨?_,?_,?_,perturb_power he hm⟩
  · intro f hf
    have ha := hm.1 _ (hb f hf).1
    have hc := hm.1 _ (hb f hf).2
    have ho := oddPart_degree f
    apply natDegree_add_le_of_degree_le
    · rw [sqSub_degree]; omega
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_X,sqSub_degree];omega)
    · rw [sqSub_degree];omega
  · intro f g hf hg a b
    simp only [perturb, oddPart_add, evenPart_add, oddPart_C_mul, evenPart_C_mul,
      hm.2.1 _ _ (hb f hf).1 (hb g hg).1, hm.2.1 _ _ (hb f hf).2 (hb g hg).2,
      sqSub_add,sqSub_mul,sqSub_C]
    ring
  · have ha := oddPart_sqSub 1
    have hb' := evenPart_sqSub 1
    rw [sqSub_one] at ha hb'
    simp [perturb,ha,hb',hm.zero,hm.2.2.1]

end CriticalFeedback.Two
