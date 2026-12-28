module

public import Solution.DividedDifference

/-! # Complex evaluation of coefficient limits and removal of one root -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

@[expose] def CLimit (n : ℕ) (u : ℕ → CPoly) (p : CPoly) : Prop :=
  p.natDegree ≤ n ∧ (∀ᶠ i in atTop, (u i).natDegree ≤ n) ∧
    ∀ k, Tendsto (fun i => (u i).coeff k) atTop (𝓝 (p.coeff k))

variable {n : ℕ} {u : ℕ → CPoly} {p : CPoly} {x : ℕ → ℂ} {z : ℂ}

theorem CLimit.along (h : CLimit n u p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    CLimit n (u ∘ φ) p :=
  ⟨h.1,hφ.eventually h.2.1,fun k => (h.2.2 k).comp hφ⟩

theorem CLimit.nonzero (h : CLimit n u p) (hp : p ≠ 0) : ∀ᶠ i in atTop, u i ≠ 0 := by
  have hh : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  filter_upwards [(h.2.2 _).eventually_ne hh] with i hi he
  exact hi (by rw [he,coeff_zero])

theorem CLimit.eval (h : CLimit n u p) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => (u i).eval (x i)) atTop (𝓝 (p.eval z)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.1)]
  refine (tendsto_finsetSum _ fun k _ => (h.2.2 k).mul (hx.pow k)).congr' ?_
  filter_upwards [h.2.1] with i hi
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le hi) (x i)).symm

theorem CLimit.tail (h : CLimit n u p) (k : ℕ) :
    CLimit n (fun i => coeffTail (u i) k) (coeffTail p k) := by
  refine ⟨(tail_degree p k).trans ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h.1)),?_,?_⟩
  · filter_upwards [h.2.1] with i hi
    exact (tail_degree _ _).trans ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hi))
  intro j
  simp only [coeff_tail]
  exact h.2.2 _

theorem CLimit.remove (h : CLimit (n+1) u p) (hx : Tendsto x atTop (𝓝 z)) :
    CLimit n (fun i => -divided (u i) (x i)) (-divided p z) := by
  refine ⟨?_,?_,?_⟩
  · rw [natDegree_neg]
    exact (divided_degree _ _).trans (Nat.sub_le_iff_le_add.mpr h.1)
  · filter_upwards [h.2.1] with i hi
    rw [natDegree_neg]
    exact (divided_degree _ _).trans (Nat.sub_le_iff_le_add.mpr hi)
  intro k
  simp only [coeff_neg,tail_divided,neg_neg]
  exact (h.tail k).eval hx

theorem CLimit.of_real {f : ℕ → RPoly} {g : RPoly} (h : PolyLimit n f g) :
    CLimit n (fun i => (f i).map Complex.ofRealHom) (g.map Complex.ofRealHom) := by
  simp only [CLimit,natDegree_map,coeff_map,Complex.ofRealHom_eq_coe]
  exact ⟨h.1,h.2.1,fun k => Complex.continuous_ofReal.continuousAt.tendsto.comp (h.coeffs k)⟩

theorem atC_limit {f : ℕ → RPoly} {g : RPoly} (h : PolyLimit n f g)
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => atC (f i) (x i)) atTop (𝓝 (atC g z)) := by
  simpa only [atC,eval_map] using (CLimit.of_real h).eval hx

end CriticalFeedback.Reflection
