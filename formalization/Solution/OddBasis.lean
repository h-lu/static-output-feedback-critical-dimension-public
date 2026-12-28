module

public import Solution.OddDerivative
public import Solution.Triangular

/-! # Odd scaled basis and the comparison of nearby opposite arguments -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {z w : ℕ → ℂ} {α : ℂ}

theorem first_scaled {q : RPoly} {k d : ℕ} (ht : Tendsto ρ atTop (𝓝[>] 0))
    (hq : q.natDegree ≤ d) (hk : q.coeff k = 1) (hl : ∀ j < k, q.coeff j = 0) :
    PolyLimit d (fun i => C ((ρ i)^k)⁻¹*dilate (ρ i) q) (X^k) := by
  refine CoeffTendsto.in_grade ?_ (Eventually.of_forall fun _ =>
    (natDegree_C_mul_le _ _).trans ((dil_degree _ _).trans hq))
  intro j
  simp only [coeff_C_mul,coeff_dilate,coeff_X_pow]
  rcases lt_trichotomy j k with hj|rfl|hj
  · simp only [hl j hj,mul_zero,ite_eq_right hj.ne]
    exact tendsto_const_nhds
  · rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually eventually_mem_nhdsWithin] with i hi
    rw [hk,mul_one,inv_mul_cancel₀ (pow_ne_zero _ (show 0 < ρ i from hi).ne')]
  rw [ite_eq_right hj.ne']
  have hh := (tendsto_nhds_of_tendsto_nhdsWithin ht).pow (j-k) |>.mul_const (q.coeff j)
  rw [zero_pow (by omega : j-k ≠ 0),zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually eventually_mem_nhdsWithin] with i hi
  have he : (ρ i)^j = (ρ i)^k*(ρ i)^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hj.le]
  rw [he,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ (show 0 < ρ i from hi).ne')]

theorem scaledOdd_limit (ha : 1 ≤ a) (hg : e.ok a)
    (ht : Tendsto ρ atTop (𝓝[>] 0)) (k : Fin e.ℓ) :
    PolyLimit (e.M a-1) (fun i => scaledOdd a e (ρ i) k) (X^(2*k.val+1)) := by
  obtain ⟨hk,hl⟩ := basis_first ha hg k
  exact first_scaled ht (natDegree_reflect_le.trans (max_le le_rfl
    ((T_degree _).le.trans (by omega)))) hk hl

theorem order_small (a : ℕ) (e : Grades) (ht : Tendsto ρ atTop (𝓝[>] 0)) :
    IsLittleO atTop (fun i => (ρ i)^(order a e)) (fun i => (ρ i)^(2*r a+1)) := by
  have hh := (tendsto_nhds_of_tendsto_nhdsWithin ht).pow (2*e.g+2)
  rw [zero_pow (by omega : 2*e.g+2 ≠ 0)] at hh
  have he := ((isLittleO_one_iff ℝ).mpr hh).mul_isBigO
    (isBigO_refl (fun i => (ρ i)^(2*r a+1)) atTop)
  refine he.congr (fun i => ?_) (fun i => one_mul _)
  rw [← pow_add,show 2*e.g+2+(2*r a+1) = order a e by unfold order;omega]

theorem Track.odd_small (hz : Track a e ρ v z α) (hw : Track a e ρ v w (-α))
    (h : coreLimit e (fun i => (v i).core) l.core) (ha : 1 ≤ a)
    (ht : Tendsto ρ atTop (𝓝[>] 0))
    (hs : IsBigO atTop (fun i => z i+w i) (fun i => (ρ i)^(order a e))) :
    let f := fun i => oddExpression a e (v i) (ρ i)
    IsLittleO atTop (fun i => f i (z i)-f i (-z i)) (fun i => (ρ i)^(2*r a+1)) := by
  intro f
  suffices IsBigO atTop (fun i => f i (z i)-f i (-z i)) (fun i => z i+w i) from
    (this.trans hs).trans_isLittleO (order_small a e ht)
  obtain ⟨R,hR⟩ := exists_gt ‖α‖
  apply IsBigO.of_bound 1
  filter_upwards [h.odd_lipschitz ha ht R,hz.vanish ha ht h,hw.vanish ha ht h,
    hz.1.norm.eventually_le_const hR,hw.1.norm.eventually_le_const (by rw [norm_neg];exact hR :
      ‖-α‖ < R)] with i hi hzi hwi hz' hw'
  have he := hi (-z i) (w i) (by rw [norm_neg];exact hz') hw'
  dsimp only [f] at he ⊢
  rw [hwi,sub_neg_eq_add,add_comm (w i)] at he
  rw [hzi,one_mul]
  exact he

theorem oddBasis : OddBasis := by
  intro a e l ρ v ha hg _ _ ht hc
  refine ⟨scaledOdd_limit ha hg ht,fun R _ => ⟨1,zero_lt_one,hc.odd_disc ha ht R⟩,?_⟩
  intro α z w hz hw hs
  exact ⟨hz.odd_small hw hc ha ht hs,hc.ratioH ha ht hz.1⟩

end CriticalFeedback.Reflection
