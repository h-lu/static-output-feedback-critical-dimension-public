module

public import Solution.Hooks

/-!
# Parity of the critical intersection number

Legendre's formula compares the numerator with the hook product one
power of two at a time. For two rows the valuation reduces instead to
the number of nonzero binary digits of the successor of the width.
-/

public section
noncomputable section
open Finset

namespace CriticalFeedback.Degree
variable {m n p : ℕ}

theorem count_one (p : ℕ) : count 1 p = 1 := by
  have h := count_product 1 p
  simp at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p) (h.trans (one_mul _).symm)

theorem count_two_factorial (p : ℕ) :
    count 2 p * (p.factorial * (p+1).factorial) = (2*p).factorial := by
  simpa [Finset.prod_range_succ] using count_product 2 p

theorem count_two_choose (p : ℕ) : count 2 p * (p+1) = Nat.choose (2*p) p := by
  have he := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2*p by omega)
  rw [show 2*p-p = p by omega, ← count_two_factorial, Nat.factorial_succ] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
  rw [he]
  ring

theorem binary_count (n : ℕ) :
    (Nat.digits 2 n).sum = (Nat.digits 2 n).count 1 ∧
    (Nat.digits 2 n).sum ≤ n ∧ ((Nat.digits 2 n).sum = 0 ↔ n = 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨he,hl,hz⟩ := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.sum_cons]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with hr | hr
    · rw [hr, zero_add, List.count_cons_of_ne zero_ne_one]
      exact ⟨he, by omega⟩
    · rw [hr, List.count_cons_self]
      exact ⟨by omega, by omega⟩

theorem binary_single (n : ℕ) :
    (Nat.digits 2 n).count 1 = 1 ↔ ∃ k : ℕ, n = 2^k := by
  rw [← (binary_count n).1]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
      exact fun k => Ne.symm (pow_ne_zero k (by decide))
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.sum_cons]
    have ht := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    constructor
    · intro h
      rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with hr | hr
      · obtain ⟨k,hk⟩ := ht.mp (by omega)
        exact ⟨k+1, by rw [pow_succ]; omega⟩
      · have hz := (binary_count (n/2)).2.2.mp (by omega)
        exact ⟨0, by rw [pow_zero]; omega⟩
    · rintro ⟨k,hk⟩
      cases k with
      | zero => simp [hk]
      | succ k =>
        rw [pow_succ] at hk
        have hh := ht.mpr ⟨k, by omega⟩
        omega

theorem count_two_valuation (p : ℕ) :
    padicValNat 2 (count 2 p) + 1 = (Nat.digits 2 (p+1)).count 1 := by
  have hp := congrArg (multiplicity 2) (count_two_factorial p)
  rw [Nat.multiplicity_mul (count_pos 2 p).ne' (by positivity),
    Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    multiplicity_factorial_mul] at hp
  have he := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := p+1)
  obtain ⟨h, hl, _⟩ := binary_count (p+1)
  rw [Nat.padicValNat_def]
  rw [show 2-1 = (1:ℕ) by decide, one_mul] at he
  omega

theorem parityArithmetic : ParityArithmetic := by
  exact ⟨fun m p _ _ _ hq =>
    ⟨hook_count m p hq, hook_le m p hq, fun h h' => hook_lt h h' (by omega)⟩,
    fun _ _ => power_between, fun p _ =>
      ⟨count_one p, count_two_choose p, count_two_valuation p⟩⟩

theorem valuation_indicator {b : ℕ} (hn : n ≠ 0) (hb : Nat.log 2 n < b) :
    n.factorization 2 = ∑ i ∈ Ico 1 b, if 2^i ∣ n then 1 else 0 := by
  have ht : n.factorization 2 < b := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact (multiplicity_le_nat_log n).trans_lt hb
  have he : (Ico 1 b).filter (fun i => 2^i ∣ n) = Ico 1 (n.factorization 2 + 1) := by
    ext i
    simp only [mem_filter, mem_Ico, Nat.prime_two.pow_dvd_iff_le_factorization hn]
    omega
  rw [Finset.sum_boole, he, Nat.card_Ico, Nat.cast_id, Nat.add_sub_cancel]

theorem hook_valuation (m p : ℕ) {b : ℕ} (hb : Nat.log 2 (m+p) < b) :
    multiplicity 2 (hookProduct m p) = ∑ k ∈ Ico 1 b, hookMultiples m p (2^k) := by
  rw [Nat.multiplicity_eq_factorization Nat.prime_two, hookProduct,
    Nat.factorization_prod_apply (fun i _ => prod_ne_zero_iff.mpr fun j _ => Nat.succ_ne_zero _)]
  simp_rw [Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)]
  have hi (i : Fin m) (j : Fin p) := valuation_indicator
    (Nat.succ_ne_zero (i.val+j.val))
    ((Nat.log_mono_right (show i.val+j.val+1 ≤ m+p by omega)).trans_lt hb)
  simp_rw [hi, hooks_indicator]
  rw [sum_comm (s := Ico 1 b)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem even_large (hm : 3 ≤ m) (hp : m ≤ p) : Even (count m p) := by
  obtain ⟨k,hk,hk'⟩ := power_between hm hp
  let b := Nat.log 2 (m*p) + 1
  have hb : Nat.log 2 (m*p) < b := Nat.lt_succ_self _
  have hkm : k ∈ Ico 1 b := by
    have he := Nat.le_log_of_pow_le (by decide : 1 < 2) hk'
    have hn : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; omega
    exact mem_Ico.mpr ⟨by omega, he.trans_lt hb⟩
  have ht : multiplicity 2 (hookProduct m p) < multiplicity 2 (m*p).factorial := by
    rw [hook_valuation m p ((Nat.log_mono_right (hk.trans hk')).trans_lt hb),
      multiplicity_factorial hb]
    refine sum_lt_sum ?_ ⟨k,hkm,hook_lt hk hk' (by positivity)⟩
    intro i hi
    exact hook_le m p (show 2^1 ≤ 2^i from Nat.pow_le_pow_right (by decide) (mem_Ico.mp hi).1)
  by_contra hn
  rw [← hook_identity, Nat.multiplicity_mul (count_pos _ _).ne' (hook_pos _ _).ne',
    multiplicity_eq_zero_of_not_dvd (fun hd => hn (even_iff_two_dvd.mpr hd)), zero_add] at ht
  exact ht.false

theorem odd_count_two (p : ℕ) :
    Odd (count 2 p) ↔ ∃ k : ℕ, p+1 = 2^k := by
  rw [← binary_single, ← count_two_valuation, Nat.padicValNat_def,
    Nat.add_left_inj, Nat.multiplicity_eq_zero_iff, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  simp [(count_pos 2 p).ne']

theorem parity_ordered (hm : 0 < m) (hp : m ≤ p) :
    Odd (count m p) ↔ m = 1 ∨ (m = 2 ∧ ∃ k : ℕ, p+1 = 2^k) := by
  by_cases h₁ : m = 1
  · simp [h₁, count_one]
  by_cases h₂ : m = 2
  · simp [h₂, odd_count_two]
  have he := even_large (by omega : 3 ≤ m) hp
  simp [← Nat.not_even_iff_odd, he, h₁, h₂]

theorem parity : Parity := by
  intro m p hm hp
  rcases le_total m p with he | he
  · rw [min_eq_left he, max_eq_right he]
    exact parity_ordered hm he
  · rw [min_eq_right he, max_eq_left he, count_symmetric]
    exact parity_ordered hp he

end CriticalFeedback.Degree
