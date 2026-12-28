module

public import Solution.RecoverChart

/-! # The two alternatives at the first limit and their common divisibility -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {y χ : Weights a} {ρ : ℝ}
  {l : Scaled} {L : ℕ → ℝ} {V : ℕ → Chart}

theorem firstLimit.high_limit (h : firstLimit a e y χ ρ L V l) (ha : 1 ≤ a) {j : ℕ}
    (hj : 1 ≤ j) (hk : j ≤ K₀ a) :
    Tendsto (fun i => (V i).high a e (L i) j) atTop
      (𝓝 (∑ t, χ t * (ρ*y t)^(j-1) *
        (truncation (K₀ a-j) (l.core.H e a (-1))).eval (ρ*y t))) := by
  have hh := h.2.2.2.1.H ha (Eventually.of_forall fun i => (h.2.1 i).2.1)
    (tendsto_nhds_of_tendsto_nhdsWithin h.1)
  have ht := trunc_limit hh.coeffs (K₀ a-j)
  simp_rw [fun i => (h.2.1 i).2.2.2.2.2.2.2 j hj hk]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (ht.eval_at _)

theorem firstLimit.zero (h : firstLimit a e y χ ρ L V l) (ha : 1 ≤ a) (hz : l.inv = 0) :
    l.u.natDegree ≤ e.s₀ := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hu := h.2.2.2.2.1
  by_cases hk : K₀ a < j-e.s₀
  · exact coeff_eq_zero_of_natDegree_lt (hu.1.trans_lt (by omega))
  have ht := h.2.2.2.2.2.2.2.mul (h.high_limit ha (j := j-e.s₀) (by omega) (by omega))
  rw [hz,zero_mul] at ht
  apply tendsto_nhds_unique (hu.coeffs j)
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [normalize,Chart.high,Nat.add_sub_of_le hj.le,coeff_C_mul]

namespace fromFirst
variable (h : fromFirst a e y χ ρ l)
include h

theorem core : l.core.ok e := by
  obtain ⟨_,_,h⟩ := h
  exact h.2.2.2.1.closed (Eventually.of_forall fun i => (h.2.1 i).2.1)

theorem unit : coeffNorm l.u = 1 := by
  obtain ⟨_,_,h⟩ := h
  exact h.unit

theorem nonnegative : 0 ≤ l.inv := by
  obtain ⟨_,_,h⟩ := h
  exact ge_of_tendsto h.2.2.2.2.2.2.2 (h.2.2.1.mono fun _ hi => (inv_pos.mpr hi).le)

theorem zero (ha : 1 ≤ a) (hz : l.inv = 0) : l.u.natDegree ≤ e.s₀ := by
  obtain ⟨_,_,h⟩ := h
  exact h.zero ha hz

theorem recovered (ha : 1 ≤ a) (hg : e.ok a) (hi : 0 < l.inv) :
    (recover a e l).ok a e y χ ρ (-1) ∧ normalize a e (-1) (recover a e l) = l := by
  obtain ⟨_,_,h⟩ := h
  exact h.recovered ha hg hi

theorem u_bound : l.u.natDegree ≤ e.s₀+K₀ a := by
  obtain ⟨_,_,h⟩ := h
  exact h.2.2.2.2.1.1

theorem div (ha : 1 ≤ a) (hg : e.ok a) : scaledDiv a e l.core (-1) l.u l.β := by
  obtain ⟨L,V,h⟩ := h
  have ht := tendsto_nhds_of_tendsto_nhdsWithin h.1
  exact scaled_limit ha hg (by norm_num) ht (Eventually.of_forall fun i => (h.2.1 i).2.1)
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 (Eventually.of_forall fun i =>
      normalize_div (h.2.1 i).2 (h.2.1 i).1.1.ne)

end fromFirst
end CriticalFeedback.Reflection
