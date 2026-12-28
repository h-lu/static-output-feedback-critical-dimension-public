module

public import Solution.CenterNodes

/-! # Closed divisibility by a family of possibly coalescing lines -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered

@[expose] def BiLim (D : ℕ) (u : ℕ → Polynomial RPoly) (F : Polynomial RPoly) : Prop :=
  F.natDegree ≤ D ∧ (∀ i, (u i).natDegree ≤ D) ∧
    ∀ j, CoeffTendsto atTop (fun i => (u i).coeff j) (F.coeff j)

namespace BiLim
variable {D K g : ℕ} {u v : ℕ → Polynomial RPoly} {F G : Polynomial RPoly}
  {a : ℕ → RPoly} {p : RPoly} {q : ℕ → ℝ} {r : ℝ}

theorem const (p : Polynomial RPoly) : BiLim p.natDegree (fun _ => p) p :=
  ⟨le_rfl,fun _ => le_rfl,fun _ => CoeffTendsto.const _ _⟩

theorem scalar (ha : CoeffTendsto atTop a p) : BiLim 0 (fun i => C (a i)) (C p) := by
  refine ⟨(natDegree_C _).le,fun _ => (natDegree_C _).le,fun j => ?_⟩
  by_cases h : j = 0
  · simpa only [h,coeff_C_zero] using ha
  simp only [coeff_C,ite_eq_right h]
  exact CoeffTendsto.const _ _

theorem sub (hu : BiLim D u F) (hv : BiLim K v G) :
    BiLim (max D K) (fun i => u i-v i) (F-G) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le_max hu.1 hv.1),
    fun i => (natDegree_sub_le _ _).trans (max_le_max (hu.2.1 i) (hv.2.1 i)),fun j => ?_⟩
  simp only [coeff_sub]
  exact (hu.2.2 j).sub (hv.2.2 j)

theorem mul (hu : BiLim D u F) (hv : BiLim K v G) :
    BiLim (D+K) (fun i => u i*v i) (F*G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hu.1 hv.1),
    fun i => natDegree_mul_le.trans (Nat.add_le_add (hu.2.1 i) (hv.2.1 i)),fun j => ?_⟩
  simp only [coeff_mul]
  exact CoeffTendsto.sum (fun _ _ => (hu.2.2 _).mul (hv.2.2 _))

theorem eval (hu : BiLim D u F) (ha : CoeffTendsto atTop a p) :
    CoeffTendsto atTop (fun i => (u i).eval (a i)) (F.eval p) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hu.1)]
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hu.2.1 _))]
  exact CoeffTendsto.sum (fun _ _ => (hu.2.2 _).mul (ha.pow _))

theorem divide (hu : BiLim D u F) (ha : CoeffTendsto atTop a p) :
    BiLim D (fun i => u i /ₘ (X-C (a i))) (F /ₘ (X-C p)) := by
  have hb (A : Polynomial RPoly) (y : RPoly) (h : A.natDegree ≤ D) :
      (A /ₘ (X-C y)).natDegree ≤ D := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _)]
    omega
  refine ⟨hb _ _ hu.1,fun i => hb _ _ (hu.2.1 i),fun j => ?_⟩
  have he (A : Polynomial RPoly) (y : RPoly) (h : A.natDegree ≤ D) :
      (A /ₘ (X-C y)).coeff j = ∑ k ∈ Icc (j+1) D, y^(k-(j+1))*A.coeff k := by
    rw [coeff_divByMonic_X_sub_C]
    refine sum_subset (Icc_subset_Icc le_rfl h) ?_
    intro k hk he
    rw [mem_Icc] at hk he
    rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  rw [he _ _ hu.1]
  simp_rw [he _ _ (hu.2.1 _)]
  exact CoeffTendsto.sum (fun _ _ => (ha.pow _).mul (hu.2.2 _))

theorem line (ht : Tendsto q atTop (𝓝 r)) (j : ℕ) :
    CoeffTendsto atTop (fun i => C ((q i)^j)*X) (C (r^j)*X) :=
  (CoeffTendsto.const _ X).C_mul (ht.pow j)

theorem factors_lim (ht : Tendsto q atTop (𝓝 r)) (g : ℕ) :
    BiLim g (fun i => factors g (q i)) (factors g r) := by
  induction g with
  | zero => simpa [factors] using const 1
  | succ g h =>
    have he := h.mul ((const X).sub (scalar (line ht g)))
    simpa only [natDegree_X,max_eq_left (by decide : 0 ≤ 1),factors_succ] using he

theorem closed (hu : BiLim D u F) (ht : Tendsto q atTop (𝓝 r))
    (h : ∀ i, factors g (q i) ∣ u i) : factors g r ∣ F := by
  induction g generalizing u F with
  | zero => simp [factors]
  | succ g ih =>
    let z (t : ℝ) := C (t^g)*X
    have hv (i) : (u i).eval (z (q i)) = 0 ∧
        factors g (q i) ∣ u i /ₘ (X-C (z (q i))) := by
      obtain ⟨B,hB⟩ := h i
      rw [hB,factors_succ,mul_comm (factors _ _),mul_assoc,mul_divByMonic_cancel_left _
        (monic_X_sub_C _),eval_mul,eval_sub,eval_X,eval_C]
      exact ⟨by simp [z],dvd_mul_right _ _⟩
    have hz : F.eval (z r) = 0 :=
      (hu.eval (line ht g)).unique (CoeffTendsto.const _ 0) (Eventually.of_forall fun i => (hv i).1)
    obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr (show IsRoot F (z r) from hz)
    have h' := ih (hu.divide (line ht g)) (fun i => (hv i).2)
    rw [hA,mul_divByMonic_cancel_left _ (monic_X_sub_C _)] at h'
    rw [hA,factors_succ,mul_comm (factors _ _)]
    exact mul_dvd_mul_left _ h'

end BiLim
end CriticalFeedback.Dilation.Centered
