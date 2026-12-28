module

public import Solution.PairCounts

/-! # Nonzero leading term for a Vandermonde with colliding parity classes -/
public section
noncomputable section
open Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ}

@[expose] def pairLead (a b : ℕ) : ℝ :=
  (-1:ℝ)^a * (if a%2 = b%2 then ((b-a:ℕ):ℝ)/2 else -2)

theorem pairLead_ne {a b : ℕ} (h : a < b) : pairLead a b ≠ 0 := by
  have hp := Nat.sub_pos_of_lt h
  apply mul_ne_zero (pow_ne_zero a (by norm_num : (-1:ℝ) ≠ 0))
  split
  · positivity
  norm_num

theorem punctured_id : Tendsto (fun q : ℝ => q) (𝓝[≠] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds

theorem pair_lead_limit {a b : ℕ} (h : a < b) :
    Tendsto (fun q : ℝ => (q^b-q^a) / δ q^multiplicity a b) (𝓝[≠] (-1)) (𝓝 (pairLead a b)) := by
  have he (q : ℝ) : q^b-q^a = q^a * (q^(b-a)-1) := by
    rw [mul_sub,← pow_add,Nat.add_sub_of_le h.le,mul_one]
  by_cases hp : a%2 = b%2
  · have hh : Even (b-a) := Nat.even_iff.mpr (by omega)
    simp only [pairLead,multiplicity,ite_eq_left hp,pow_one,he,mul_div_assoc]
    exact (punctured_id.pow a).mul (even_limit hh)
  have hh : Odd (b-a) := Nat.odd_iff.mpr (by omega)
  simp only [pairLead,multiplicity,ite_eq_right hp,pow_zero,he,div_one]
  exact (punctured_id.pow a).mul ((odd_limit hh).mono_left nhdsWithin_le_nhds)

@[expose] def vanderLead (a : Fin n → ℕ) := ∏ i, ∏ j ∈ Ioi i, pairLead (a i) (a j)

theorem vanderLead_ne {a : Fin n → ℕ} (h : StrictMono a) : vanderLead a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ hj =>
    pairLead_ne (h (mem_Ioi.mp hj))

theorem vander_limit {a : Fin n → ℕ} (h : StrictMono a) :
    Tendsto (fun q : ℝ => (vandermonde fun i => q^a i).det / δ q^sameParityPairs a univ)
      (𝓝[≠] (-1)) (𝓝 (vanderLead a)) := by
  simp only [vanderLead,det_vandermonde,← sum_multiplicities,← prod_pow_eq_pow_sum,
    ← prod_div_distrib]
  exact tendsto_finsetProd _ fun _ _ => tendsto_finsetProd _ fun _ hj =>
    pair_lead_limit (h (mem_Ioi.mp hj))

end CriticalFeedback.Dilation.Move

