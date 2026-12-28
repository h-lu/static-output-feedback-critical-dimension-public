module

public import Solution.GradeTable
public import Solution.NodeRule

/-! # Evaluating polynomial symbols on the dilation operator -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation

theorem validQ.delta {q : ℝ} (hq : validQ q) : δ q ≠ 0 := sub_ne_zero.mpr hq.sq_ne

namespace Move
variable {n k : ℕ} {s : Lists} {q : ℝ} {x : Sample s} {U Y : Vec n} {p : RPoly}

theorem action_coeff (q : ℝ) (p : RPoly) (Y : Vec n) (i : Fin n) (k : ℕ) :
    (action q p Y i).coeff k = p.eval (q^k) * (Y i).coeff k := by
  rw [action,finsetSum_coeff,eval_eq_sum_range' (Nat.lt_succ_self _),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul]
  change _ * (dilHom _ _).coeff _ = _
  rw [coeff_dilHom,← pow_mul,← pow_mul,mul_comm j k,mul_assoc]

theorem action_apply (h : ∀ i < k, applyV U (step q Y i) = 0) (hp : p.natDegree ≤ k) :
    applyV U (action q p Y) = C (p.coeff k) * applyV U (step q Y k) := by
  rw [applyV]
  simp only [action,mul_sum]
  rw [sum_comm,sum_eq_single k]
  · rw [applyV,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro j hj hk
    rw [mem_range] at hj
    simp_rw [mul_left_comm _ (C (p.coeff j)),← mul_sum]
    change C _ * applyV U (step q Y j) = 0
    rw [h j (by omega),mul_zero]
  intro hk
  rw [mem_range] at hk
  simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]

theorem valid_near : ∀ᶠ q in 𝓝[≠] (-1:ℝ), validQ q := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with q hn hq
  exact ⟨hq,hn⟩

theorem double_limit (k : ℕ) :
    Tendsto (fun q : ℝ => (q^(2*k)-1)/δ q) (𝓝[≠] (-1)) (𝓝 (k:ℝ)) := by
  have ht : Tendsto (fun q : ℝ => q^2) (𝓝[≠] (-1)) (𝓝 1) := by
    have h : Tendsto (fun q : ℝ => q) (𝓝[≠] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds
    simpa using h.pow 2
  have he := tendsto_finsetSum (range k) (fun i _ => ht.pow i)
  simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at he
  apply he.congr'
  filter_upwards [valid_near] with q hq
  rw [geom_sum_eq hq.sq_ne,pow_mul,δ]

theorem even_limit (hk : Even k) :
    Tendsto (fun q : ℝ => (q^k-1)/δ q) (𝓝[≠] (-1)) (𝓝 ((k:ℝ)/2)) := by
  obtain ⟨j,hj⟩ := hk
  rw [hj,← two_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact double_limit _

theorem odd_limit (hk : Odd k) :
    Tendsto (fun q : ℝ => q^k-1) (𝓝 (-1)) (𝓝 (-2)) := by
  have ht : Tendsto (fun q : ℝ => q) (𝓝 (-1)) (𝓝 (-1)) := tendsto_id
  have he := (ht.pow k).sub_const 1
  norm_num [hk.neg_one_pow] at he
  exact he

theorem symbolAction : SymbolAction := by
  refine ⟨fun _ => action_coeff,fun k => ⟨double_limit k,even_limit,odd_limit⟩,?_⟩
  intro s q x _ _ hx
  constructor
  · intro p hp
    rw [action_apply hx.F hp,hx.J];ring
  intro p hp
  rw [action_apply hx.G hp,hx.W];ring

end Move
end CriticalFeedback.Dilation
