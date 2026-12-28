module

public import Solution.ShiftedNormal

/-! # Limits of coefficient frames and the scalar in the normal equation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a b c : ℕ} {Y : ℕ → Three a} {Y₀ : Three a}
  {f g u : ℕ → Row} {f₀ g₀ u₀ : Row} {lam κ : ℕ → ℝ}

theorem entry_limit {Y : ℕ → Mat ℝ b c} {Y₀ : Mat ℝ b c} (hy : Tendsto Y atTop (𝓝 Y₀))
    (k : Fin b) (j : Fin c) : Tendsto (fun i => Y i k j) atTop (𝓝 (Y₀ k j)) :=
  (show Continuous (fun M : Mat ℝ b c => M k j) by fun_prop).continuousAt.tendsto.comp hy

theorem F_limit (ha : 1 ≤ a) (hy : Tendsto Y atTop (𝓝 Y₀)) :
    vlim (d a) (fun i => F a (Y i)) (F a Y₀) := by
  intro j
  refine ⟨F_bound ha _ _,Eventually.of_forall fun i => F_bound ha _ _,?_⟩
  exact CoeffTendsto.sum (u := fun i k => C (Y i k j) * topBasis a k)
    fun k _ => (CoeffTendsto.const _ _).C_mul (entry_limit hy k j)

theorem G_limit (ha : 1 ≤ a) (hy : Tendsto Y atTop (𝓝 Y₀)) :
    vlim (d a) (fun i => G a (Y i)) (G a Y₀) := by
  intro j
  refine ⟨G_bound ha _ _,Eventually.of_forall fun i => G_bound ha _ _,?_⟩
  exact CoeffTendsto.sum (u := fun i k => C (Y i k j) * bottomBasis a k)
    fun k _ => (CoeffTendsto.const _ _).C_mul (entry_limit hy k j)

theorem cross_limit (hf : vlim b f f₀) (hg : vlim c g g₀) :
    vlim (b+c) (fun i => cross (f i) (g i)) (cross f₀ g₀) := by
  have h (j k : Fin 3) : PolyLimit (b+c) (fun i => f i j*g i k-f i k*g i j)
      (f₀ j*g₀ k-f₀ k*g₀ j) := by
    rw [← max_self (b+c)]
    exact ((hf j).prod (hg k)).sub ((hf k).prod (hg j))
  intro j
  fin_cases j
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

theorem scalar_factor_limit {p q : ℕ → RPoly} {P Q : RPoly}
    (hp : CoeffTendsto atTop p P) (hq : CoeffTendsto atTop q Q)
    (hne : Q ≠ 0) (he : ∀ i, p i = C (κ i) * q i) :
    ∃ r, Tendsto κ atTop (𝓝 r) := by
  let j := Q.natDegree
  have hj : Q.coeff j ≠ 0 := leadingCoeff_ne_zero.mpr hne
  refine ⟨_,((hp j).div (hq j) hj).congr' ?_⟩
  filter_upwards [(hq j).eventually_ne hj] with i hi
  change (p i).coeff j / (q i).coeff j = κ i
  rw [he,coeff_C_mul,mul_div_cancel_right₀ _ hi]

theorem normal_equation_limit (ha : 1 ≤ a) (hp : PairFrame a f₀ g₀)
    (hf : vlim (d a) f f₀) (hg : vlim (d a) g g₀) (hu : vlim b u u₀)
    (hl : Tendsto lam atTop (𝓝 (-1)))
    (h : ∀ i, NormalEquation a (lam i) (f i) (g i) (u i) (κ i)) :
    ∃ r, Tendsto κ atTop (𝓝 r) ∧ NormalEquation a (-1) f₀ g₀ u₀ r := by
  have hc := cross_limit hu (hu.dilate hl)
  have ht (j : Fin 3) : CoeffTendsto atTop
      (fun i => X * normalRhs a (lam i) (f i) (g i) j) (X * normalRhs a (-1) f₀ g₀ j) :=
    (CoeffTendsto.const _ X).mul (((CoeffTendsto.const _ (Q a)).mul
      ((hf.dilate hl) j).coeffs).sub ((CoeffTendsto.const _ (E a)).mul ((hg.dilate hl) j).coeffs))
  have he (j : Fin 3) (i : ℕ) :
      cross (u i) (moveRow (lam i) (u i)) j = C (κ i) * (X * normalRhs a (lam i) (f i) (g i) j) := by
    rw [(h i).2.2];ring
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (rhs_ne ha hp (by norm_num : (-1 : ℝ) ≠ 0))
  obtain ⟨r,hr⟩ := scalar_factor_limit (hc j).coeffs (ht j) (mul_ne_zero X_ne_zero hj) (he j)
  refine ⟨r,hr,(hu.apply hf).coeffs.unique (.const _ 0) (.of_forall fun i => (h i).1),
    (hu.apply hg).coeffs.unique (.const _ 0) (.of_forall fun i => (h i).2.1),fun k => ?_⟩
  rw [mul_assoc,mul_left_comm]
  exact (hc k).coeffs.unique ((ht k).C_mul hr) (.of_forall (he k))

theorem normalLimit : NormalLimit := by
  intro a lam κ Y U Y₀ U₀ ha hl h hy hu
  have hs : Y₀ ∈ stiefel 3 (N a) :=
    compact_stiefel.isClosed.mem_of_tendsto hy (Eventually.of_forall fun i => (h i).1)
  have hp := (frame_iff_pair ha Y₀).mp (stiefel_frame hs)
  have ht : vlim (2*d a) U U₀ := hu
  have hn : U₀ ≠ 0 := normV_eq_zero.not.mp (by rw [ht.unit (fun i => (h i).2.2.1)];norm_num)
  obtain ⟨r,hr,he⟩ := normal_equation_limit ha hp (F_limit ha hy) (G_limit ha hy)
    ht (tendsto_nhdsWithin_iff.mp hl).1 (fun i => (h i).2.2.2)
  obtain ⟨hp₁,hp₂⟩ := reflect_perp ha hp.1 he hn
  obtain ⟨h₁,h₂⟩ := split_perp he.1 hp₁
  obtain ⟨h₃,h₄⟩ := split_perp he.2.1 hp₂
  refine ⟨hr.isBigO_one ℝ,?_,fun k => orth_limit (rescaled_limit hl hu k) ?_⟩
  · rintro D (rfl|rfl|rfl|hD)
    · exact h₁
    · exact h₂
    · exact h₃
    · rw [Set.mem_singleton_iff.mp hD];exact h₄
  exact Eventually.of_forall fun i => sample_orth ha
    ((frame_iff_pair ha _).mp (stiefel_frame (h i).1)) (h i).2.2.2 k

end CriticalFeedback.Reflection
