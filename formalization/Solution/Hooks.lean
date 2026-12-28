module

public import Solution.Product

/-!
# Divisibility counts in a rectangle

In a row numbered i the hooks comprise i+1 through i+p. The count is
a difference of quotients. Summing the carry terms over the rows leaves
one incomplete period. Its contribution is a truncated subtraction.
-/

public section
noncomputable section
open Finset

namespace CriticalFeedback.Degree
variable {m p q : ℕ}

theorem hooks_indicator (m p q : ℕ) :
    hookMultiples m p q = ∑ i : Fin m, ∑ j : Fin p,
      if q ∣ i.val + j.val + 1 then 1 else 0 := by
  rw [hookMultiples, Set.ncard_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Fintype.sum_prod_type (fun a : Fin m × Fin p => if q ∣ a.1.val+a.2.val+1 then (1:ℕ) else 0),
    Finset.sum_boole, Nat.cast_id]

theorem row_multiples (i p q : ℕ) :
    (∑ j ∈ range p, if q ∣ i+j+1 then 1 else 0) + i/q = (i+p)/q := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, ← Nat.add_assoc i p, Nat.succ_div, ← ih]
    omega

theorem hooks_rows (m p : ℕ) (hq : 2 ≤ q) :
    hookMultiples m p q = ∑ i ∈ range m, (p/q + if q ≤ i%q + p%q then 1 else 0) := by
  rw [hooks_indicator, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if q ∣ i.val+j+1 then (1 : ℕ) else 0)]
  have he := row_multiples i.val p q
  rw [Nat.add_div (by omega : 0 < q)] at he
  omega

theorem carry_total (m p : ℕ) (hq : 2 ≤ q) :
    hookMultiples m p q = m*(p/q) + m/q*(p%q) + (m%q + p%q - q) := by
  have hq' : 0 < q := by omega
  have hs := Nat.mod_lt p hq'
  rw [hooks_rows _ _ hq]
  induction m with
  | zero => simp; omega
  | succ m ih =>
    have hr := Nat.mod_lt m hq'
    have hrem := Nat.div_add_mod m q
    have hrem' := Nat.div_add_mod (m+1) q
    have hdiv : (m+1)/q = m/q + if q ≤ m%q + 1 then 1 else 0 := by
      rw [Nat.add_div hq', Nat.div_eq_of_lt (by omega : 1 < q),
        Nat.mod_eq_of_lt (by omega : 1 < q), add_zero]
    rw [sum_range_succ, ih, hdiv, Nat.succ_mul]
    rw [hdiv] at hrem'
    by_cases h : q ≤ m%q + 1
    · rw [ite_eq_left h, Nat.mul_add, Nat.mul_one] at hrem'
      rw [ite_eq_left h, Nat.succ_mul]
      split <;> omega
    · rw [ite_eq_right h, add_zero] at hrem'
      rw [ite_eq_right h, add_zero]
      split <;> omega

theorem hook_count (m p : ℕ) (hq : 2 ≤ q) :
    hookMultiples m p q = m/q*(p/q)*q + m/q*(p%q) + p/q*(m%q) + (m%q + p%q - q) := by
  rw [carry_total m p hq]
  have he : m*(p/q) = (m%q + m/q*q)*(p/q) := by rw [Nat.mod_add_div']
  rw [he]
  ring

theorem carry_bound {r s : ℕ} (hr : r < q) (hs : s < q) : (r+s-q)*q ≤ r*s := by
  by_cases ht : r+s ≤ q
  · rw [Nat.sub_eq_zero_of_le ht, zero_mul]
    exact Nat.zero_le _
  · have he : (q-r)*(q-s) + (r+s-q)*q = r*s := by
      zify [hr.le, hs.le, le_of_not_ge ht]
      ring
    omega

theorem hook_le (m p : ℕ) (hq : 2 ≤ q) : hookMultiples m p q ≤ m*p/q := by
  have hq' : 0 < q := by omega
  rw [Nat.le_div_iff_mul_le hq', hook_count m p hq, add_mul]
  calc
    _ ≤ (m/q*(p/q)*q + m/q*(p%q) + p/q*(m%q))*q + m%q*(p%q) :=
      Nat.add_le_add_left (carry_bound (Nat.mod_lt m hq') (Nat.mod_lt p hq')) _
    _ = (m%q + (m/q)*q) * (p%q + p/q*q) := by ring
    _ = _ := by rw [Nat.mod_add_div', Nat.mod_add_div']

theorem hook_lt (h : m+p ≤ q) (hq : q ≤ m*p) (hpos : 0 < q) :
    hookMultiples m p q < m*p/q := by
  have he : hookMultiples m p q = 0 := by
    rw [hooks_indicator]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    exact ite_eq_right (fun hd => by
      have := Nat.le_of_dvd (by omega : 0 < i.val+j.val+1) hd
      omega)
  rw [he]
  exact Nat.div_pos hq hpos

theorem power_between (hm : 3 ≤ m) (hp : m ≤ p) :
    ∃ k : ℕ, m+p ≤ 2^k ∧ 2^k ≤ m*p := by
  by_cases h : m = 3 ∧ p = 3
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨3, by decide, by decide⟩
  have h4 : 4 ≤ p := by omega
  have hb : 2 * (m+p-1) ≤ m*p := by
    have ha := Nat.mul_le_mul_right p hm
    have hc := Nat.mul_le_mul_left (m-3) h4
    rw [Nat.sub_mul, Nat.sub_mul] at hc
    omega
  let k := Nat.log 2 (m*p)
  refine ⟨k, ?_, Nat.pow_log_le_self 2 (by positivity)⟩
  have ht : m*p < 2^k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  omega

end CriticalFeedback.Degree
