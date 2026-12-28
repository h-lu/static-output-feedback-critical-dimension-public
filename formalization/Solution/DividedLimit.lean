module

public import Solution.UniformCore

/-! # Continuity of the divided difference, including repeated nodes -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a n : ℕ} {e : Grades} {p : ℕ → RPoly} {P : RPoly}
  {x : ℕ → ℝ} {t : ℝ}

theorem divided_coeff (p : RPoly) (x : ℝ) (k : ℕ) :
    (divided p x).coeff k = x * (divided p x).coeff (k+1) - p.coeff (k+1) := by
  rw [divided_next p x,sub_sub_cancel]

theorem divided_limit (hp : PolyLimit n p P) (hx : Tendsto x atTop (𝓝 t)) :
    PolyLimit n (fun i => divided (p i) (x i)) (divided P t) := by
  have h (p : RPoly) (x : ℝ) (hd : p.natDegree ≤ n) : (divided p x).natDegree ≤ n :=
    (divided_degree _ _).trans ((Nat.sub_le _ _).trans hd)
  refine ⟨h _ _ hp.1,hp.2.1.mono (fun i hi => h _ _ hi),fun j => ?_⟩
  let good (k : ℕ) := Tendsto (fun i => (divided (p i) (x i)).coeff k) atTop
    (𝓝 ((divided P t).coeff k))
  have high (k : ℕ) (hk : n < k) : good k := by
    unfold good
    rw [coeff_eq_zero_of_natDegree_lt ((h _ _ hp.1).trans_lt hk)]
    exact tendsto_const_nhds.congr' (hp.2.1.mono fun i hi =>
      (coeff_eq_zero_of_natDegree_lt ((h _ _ hi).trans_lt hk)).symm)
  have prev (k : ℕ) (h : good (k+1)) : good k := by
    unfold good
    simp_rw [divided_coeff _ _ k]
    exact (hx.mul h).sub (hp.coeffs _)
  rcases le_or_gt j (n+1) with hj|hj
  · exact Nat.decreasingInduction (motive := fun k _ => good k)
      (fun k _ => prev k) (high _ (Nat.lt_succ_self _)) hj
  exact high _ (by omega)

theorem sum_limit {ι : Type} {u : ℕ → ι → RPoly} {z : ι → RPoly} (s : Finset ι)
    (h : ∀ i ∈ s, PolyLimit n (fun j => u j i) (z i)) :
    PolyLimit n (fun i => ∑ j ∈ s, u i j) (∑ j ∈ s, z j) := by
  apply (CoeffTendsto.sum (fun i hi => (h i hi).coeffs)).in_grade
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => (h i hi).2.1)] with j hj
  exact natDegree_sum_le_of_forall_le _ _ hj

@[expose] def dividedSum (a : ℕ) (y χ : Weights a) (ρ : ℝ) (p : RPoly) :=
  ∑ i, C (χ i)*divided p (ρ*y i)

theorem dividedSum_limit (hp : PolyLimit n p P) (hx : Tendsto x atTop (𝓝 t))
    (a : ℕ) (y χ : Weights a) :
    PolyLimit n (fun i => dividedSum a y χ (x i) (p i)) (dividedSum a y χ t P) := by
  apply sum_limit
  intro i _
  exact (divided_limit hp (hx.mul_const (y i))).scaled tendsto_const_nhds

theorem uniform_dividedSum (ha : 1 ≤ a) (e : Grades) (y χ : Weights a) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ lam : ℝ, |ρ| ≤ 1 → |lam+1| ≤ 1/2 → ∀ x : Core, x.ok e →
      coeffNorm (dividedSum a y χ ρ (x.H e a lam)) ≤ B := by
  let ι := CoreBox e × {r : ℝ // |r| ≤ 1}
  let f (i : ι) := coeffNorm (dividedSum a y χ i.2.val (i.1.v.H e a i.1.lam))
  suffices ∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B by
    obtain ⟨B,hB,h⟩ := this
    exact ⟨B,hB,fun ρ lam hρ hl x hx => h (⟨x,lam,hx,hl⟩,⟨ρ,hρ⟩)⟩
  apply compact_bound
  intro u
  obtain ⟨φ,z,hφ,hz,ht⟩ := CoreBox.compact (fun i => (u i).1)
  obtain ⟨ψ,r,hψ,hr⟩ := compact_abs (x := fun i => (u (φ i)).2.val)
    (B := 1) (fun i => (u _).2.property)
  have hh := hz.H ha (Eventually.of_forall fun _ => (u _).1.core) ht
  exact ⟨_,_,hφ.comp hψ,Converges.coeffNorm (dividedSum_limit (hh.along hψ.tendsto_atTop) hr _ y χ)⟩

end CriticalFeedback.Reflection
