module

public import Solution.ListSelections
public import Solution.Reciprocal

/-! # Clearing powers of t after the substitution u = t - 1/t -/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

@[simp] theorem pullHom_C (r : ℝ) : pullHom (C r) = algebraMap ℝ RF r := eval₂_C _ _
@[simp] theorem pullHom_X : pullHom X = cover := eval₂_X _ _

@[expose] def cleared (b : ℕ) (p : RPoly) : RPoly :=
  ∑ j ∈ range (b+1), C (p.coeff j) * (X^(b-j) * (X^2-1)^j)

theorem cleared_embed {b : ℕ} {p : RPoly} (h : p.natDegree ≤ b) :
    embed (cleared b p) = t^b * pullHom p := by
  have he : (t : RF)^2 - 1 = t * cover := by
    rw [cover,mul_sub,mul_inv_cancel₀ t_ne,sq]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)]
  rw [cleared,map_sum,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [map_mul,embed_C,map_mul,map_pow,map_pow,map_sub,map_pow,map_one,map_mul,pullHom_C,
    map_pow,pullHom_X,← show t = embed X from rfl,he,mul_pow,← mul_assoc (t^(b-j)),
    ← pow_add,Nat.sub_add_cancel hj']
  ring

theorem cover_unit (j : ℕ) :
    ((X^2-1 : RPoly)^j).natDegree = j*2 ∧ ((X^2-1 : RPoly)^j).coeff (j*2) = 1 := by
  have he : ((X^2-1 : RPoly)^j).natDegree = j*2 := by
    rw [natDegree_pow,← C_1,natDegree_X_pow_sub_C]
  exact ⟨he,he ▸ (show ((X^2-1 : RPoly)^j).coeff ((X^2-1 : RPoly)^j).natDegree = 1 from
    (monic_X_pow_sub_one (R := ℝ) (n := 2) (by decide)).pow j)⟩

theorem coeff_cleared {b n : ℕ} {p : RPoly} (h : p.natDegree ≤ n) (hn : n ≤ b) :
    (cleared b p).coeff (b+n) = p.coeff n := by
  rw [cleared,finsetSum_coeff,Finset.sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),show b+n-(b-n)=n*2 by omega,
      (cover_unit n).2,mul_one]
  intro i hi he
  rw [coeff_C_mul]
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have hi' := mem_range.mp hi
    rw [coeff_X_pow_mul',ite_eq_left (by omega),coeff_eq_zero_of_natDegree_lt
      (by rw [(cover_unit i).1];omega :
        ((X^2-1 : RPoly)^i).natDegree < b+n-(b-i)),mul_zero]
  rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hlt),zero_mul]

theorem cleared_range {b : ℕ} {u : ℤ} {p : RPoly} (h : grade u p) :
    grade (b+u) (cleared b p) ∧
      ∀ i : ℕ, (i:ℤ) < b-u → (cleared b p).coeff i = 0 := by
  have hc (i : ℕ) (hi : (i:ℤ) > u) : p.coeff i = 0 := by
    rcases h with rfl|h
    · exact coeff_zero _
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  constructor
  · apply grade.sum
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hle : (j:ℤ) ≤ u
    · right
      apply le_trans (Int.ofNat_le.mpr (natDegree_C_mul_le _ _))
      apply le_trans (Int.ofNat_le.mpr natDegree_mul_le)
      rw [natDegree_X_pow,(cover_unit j).1]
      omega
    exact Or.inl (by rw [hc j (by omega),C_0,zero_mul])
  · intro i hi
    rw [cleared,finsetSum_coeff]
    apply sum_eq_zero
    intro j _
    rw [coeff_C_mul]
    by_cases hle : (j:ℤ) ≤ u
    · rw [coeff_X_pow_mul',ite_eq_right (by omega),mul_zero]
    rw [hc j (by omega),zero_mul]

theorem pull_injective : Function.Injective pullHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h := cleared_embed (p := f) le_rfl
  rw [hf,mul_zero] at h
  have he := embed_injective (h.trans (map_zero _).symm)
  by_contra hne
  exact leadingCoeff_ne_zero.mpr hne ((coeff_cleared (p := f) le_rfl le_rfl).symm.trans
    (by rw [he,coeff_zero]))

end CriticalFeedback.Dilation

