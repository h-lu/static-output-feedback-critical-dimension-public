module

public import Solution.FormCompact

/-! # Moving targets, their scaled differences and uniform separation near the reflection -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {ι : Type} {l : Filter ι} {f : ι → RPoly} {F : RPoly} {k : ℕ}

theorem norm_difference (h : Converges l k f F) {P : RPoly} (hp : grade k P) :
    Tendsto (fun i => coeffNorm (f i-P)) l (𝓝 (coeffNorm (F-P))) := by
  have ht (g : RPoly) (hg : g.natDegree ≤ k) :
      Real.sqrt (coeffDot k (g-P) (g-P)) = coeffNorm (g-P) := by
    rw [← coeffNorm_sq ((natDegree_sub_le g P).trans (max_le hg (grade_nat.mp hp))),
      Real.sqrt_sq (coeffNorm_nonneg _)]
  rw [← ht F h.1]
  have hd := h.coeffs.sub (CoeffTendsto.const l P)
  exact (hd.dot hd k).sqrt.congr' (h.2.1.mono fun _ hg => ht _ hg)

theorem delta_limit {q : ι → ℝ} (hq : Tendsto q l (𝓝 (-1))) :
    Tendsto (fun i => δ (q i)) l (𝓝 0) := by
  simpa [δ] using (hq.pow 2).sub_const 1

theorem limit_punctured {q : ι → ℝ} (hq : Tendsto q l (𝓝 (-1))) (hv : ∀ i, validQ (q i)) :
    Tendsto q l (𝓝[≠] (-1)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hq,Eventually.of_forall fun i => (hv i).2⟩

namespace Move
variable {d : Size} {γ : ℝ}

@[expose] def slope (f : ℝ → RPoly) (γ q : ℝ) :=
  C (δ q)⁻¹ * (f (center γ q)-f 0)

theorem slope_limit {f : ℝ → RPoly}
    (h : Converges (𝓝[≠] (0:ℝ)) k (fun c => C c⁻¹*(f c-f 0)) F) (γ : ℝ) :
    Converges (𝓝[≠] (-1:ℝ)) k (slope f γ) (C γ*F) := by
  by_cases hz : γ = 0
  · unfold slope
    simp only [hz,center,zero_mul,sub_self,mul_zero,map_zero]
    exact ⟨by simp,Eventually.of_forall fun _ => by simp,CoeffTendsto.const _ _⟩
  have hc : Tendsto (center γ) (𝓝[≠] (-1:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,valid_near.mono fun q hq => mul_ne_zero hz hq.delta⟩
    have ht : Tendsto (fun q : ℝ => q) (𝓝[≠] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds
    unfold center
    simpa only [mul_zero] using (delta_limit ht).const_mul γ
  have he := h.along hc
  have ht : Converges (𝓝[≠] (-1:ℝ)) k
      (fun q => C γ * (C (center γ q)⁻¹ * (f (center γ q)-f 0))) (C γ*F) :=
    ⟨(natDegree_C_mul_le _ _).trans he.1,he.2.1.mono fun _ hi => (natDegree_C_mul_le _ _).trans hi,
      he.coeffs.C_mul tendsto_const_nhds⟩
  apply ht.congr
  exact Eventually.of_forall fun q => by
    simp only [slope,center,← mul_assoc,← map_mul,mul_inv,mul_inv_cancel_left₀ hz]

theorem moving_limit {f : ℝ → RPoly} {a : ℕ}
    (h : Converges (𝓝[≠] (0:ℝ)) k (fun c => C c⁻¹*(f c-f 0)) F)
    (hg : ∀ c, grade a (f c)) (γ : ℝ) :
    Converges (𝓝[≠] (-1:ℝ)) a (fun q => f (center γ q)) (f 0) := by
  refine ⟨grade_nat.mp (hg _),Eventually.of_forall fun _ => grade_nat.mp (hg _),?_⟩
  have ht : Tendsto (fun q : ℝ => q) (𝓝[≠] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds
  have he := ((slope_limit h γ).coeffs.C_mul (delta_limit ht)).add
    (CoeffTendsto.const _ (f 0))
  rw [map_zero,zero_mul,zero_add] at he
  apply he.congr
  filter_upwards [valid_near] with q hq
  rw [slope,← mul_assoc,← map_mul,mul_inv_cancel₀ hq.delta,map_one,one_mul,sub_add_cancel]

theorem target_limits (hd : d.valid) (hm : d.moving) (γ : ℝ) :
    Converges (𝓝[≠] (-1:ℝ)) (layout d).jGrade (fun q => J d (center γ q)) (J d 0) ∧
    Converges (𝓝[≠] (-1:ℝ)) (layout d).wGrade (fun q => W d (center γ q)) (W d 0) ∧
    Converges (𝓝[≠] (-1:ℝ)) d.L (slope (J d) γ) (C γ*(X*sqSub (K d))) ∧
    Converges (𝓝[≠] (-1:ℝ)) d.L (slope (W d) γ) (C γ*dotW d) := by
  obtain ⟨_,_,_,hj,hw⟩ := targetDerivative d hd hm
  exact ⟨moving_limit hj (fun c => (targets hd hm c).1) γ,
    moving_limit hw (fun c => (targets hd hm c).2.1) γ,slope_limit hj γ,slope_limit hw γ⟩

theorem w₀_lt (hd : d.valid) (hm : d.moving) : (layout d).w₀ < (J d 0).natDegree := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hw,_⟩ := gradeTable d hd hm
  rw [(shapes hd hm).1,sqSub_degree,(node_degrees hd hm).2.1,mul_comm]
  exact hw

theorem separation_near (hd : d.valid) (hm : d.moving) (γ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : ℝ, validQ q → |q+1| < r →
      ∀ j w, PolyLimit (layout d).jGrade j (J d (center γ q)) →
        PolyLimit (layout d).wGrade w (W d (center γ q)) →
        separated (layout d).j₀ (layout d).w₀ j w := by
  obtain ⟨_,_,hj,hw⟩ := targets hd hm 0
  obtain ⟨r,c,hr,hc,h⟩ := uniformSeparation _ _ (layout d).j₀ _ hj hw
    (shapes hd hm).2.2 (.inr (w₀_lt hd hm))
  obtain ⟨hJ,hW,_⟩ := target_limits hd hm γ
  have hj' := norm_difference hJ (targets hd hm 0).1
  have hw' := norm_difference hW (targets hd hm 0).2.1
  rw [sub_self,coeffNorm_zero] at hj' hw'
  have he := (hj'.eventually (gt_mem_nhds hr)).and (hw'.eventually (gt_mem_nhds hr))
  obtain ⟨b,hb,hs⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨b,hb,?_⟩
  intro q hq hq' j w hj hw
  obtain ⟨hu,hv⟩ := hs (show q ∈ Metric.ball (-1:ℝ) b ∩ {(-1:ℝ)}ᶜ from
    ⟨by simpa [Metric.mem_ball,Real.dist_eq] using hq',hq.2⟩)
  refine ⟨c,hc,?_⟩
  filter_upwards [(norm_difference hj (targets hd hm 0).1).eventually (gt_mem_nhds hu),
    (norm_difference hw (targets hd hm 0).2.1).eventually (gt_mem_nhds hv)] with i hi hi'
  exact fun D H => h _ _ D H hi hi'

end Move
end CriticalFeedback.Dilation
