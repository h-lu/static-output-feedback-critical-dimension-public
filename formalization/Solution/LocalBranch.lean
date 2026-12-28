module

public import Solution.SectionIncidence
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! Local branches of a Schubert section, including sections meeting a
codimension one cell transversally. -/

public section
noncomputable section
open Matrix Filter Topology
open scoped Classical

namespace CriticalFeedback

theorem implicit_simple {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {f : E → F → G} {s : E} {x : F}
    (hf : ContDiff ℂ 1 (fun u : E × F => f u.1 u.2))
    (hx : f s x = 0) (hd : Function.Bijective (fderiv ℂ (f s) x)) :
    ∃ g : E → F, g s = x ∧ ContinuousAt g s ∧
      (∀ᶠ t in 𝓝 s, f t (g t) = 0) ∧
      ∀ᶠ u : E × F in 𝓝 (s,x), f u.1 u.2 = 0 → u.2 = g u.1 := by
  let A := fun u : E × F => f u.1 u.2
  have ha : HasStrictFDerivAt A (fderiv ℂ A (s,x)) (s,x) := hf.hasStrictFDerivAt one_ne_zero
  have hi : ((fderiv ℂ A (s,x)).comp (.inr ℂ E F)).IsInvertible := by
    have he : fderiv ℂ (f s) x = (fderiv ℂ A (s,x)).comp (.inr ℂ E F) :=
      (ha.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
    rw [← he]
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hd.1)
      (LinearMap.range_eq_top.mpr hd.2),rfl⟩
  have hu := ha.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  refine ⟨ha.implicitFunctionOfProdDomain hi, hu.self_of_nhds.mp rfl,
    (ha.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).continuousAt, ?_, ?_⟩
  · exact (ha.eventually_apply_implicitFunctionOfProdDomain hi).mono fun _ h => h.trans hx
  · exact hu.mono fun u h he => (h.mp (he.trans hx.symm)).symm

namespace Degree
variable {m N k : ℕ} {I J : Pivot m N} {H : Forms ℂ m N k}

theorem joint_smooth (I J : Pivot m N) (k : ℕ) :
    ContDiff ℂ 1 (fun u : Forms ℂ m N k × (Free I J → ℂ) => chartEq I J u.1 u.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold chartEq equations
  apply ContDiff.sum
  intro L _
  exact ((contDiff_apply _ _ L).comp ((contDiff_apply _ _ i).comp contDiff_fst)).mul
    ((poly_plucker _ _ _).smooth.comp contDiff_snd)

theorem continuous_chart (I J : Pivot m N) : Continuous (chart I J) :=
  continuous_matrix fun i j => (poly_chart I J i j).smooth.continuous

@[expose] def chartInverse (I J : Pivot m N) (Y : Mat ℂ N m) : Free I J → ℂ :=
  readChart I J (normalizedBasis Y J.val)

theorem chartInverse_at {Y : Mat ℂ N m} (h : plucker Y J ≠ 0) :
    ContinuousAt (chartInverse I J) Y := by
  have hr : Continuous (readChart I J) := continuous_pi fun u => continuous_apply_apply _ _
  exact hr.continuousAt.comp (mat_mul_at continuousAt_id
    (mat_inv_at (continuous_id.matrix_submatrix _ _).continuousAt h))

theorem chart_inverse_of_span (x : Free I J → ℂ) {Y : Mat ℂ N m}
    (hy : Frame Y) (he : spanCols Y = spanCols (chart I J x)) :
    plucker Y J ≠ 0 ∧ chartInverse I J Y = x := by
  obtain ⟨D,hd,rfl⟩ := (change_basis hy).mp he.symm
  have hj : plucker (chart I J x * D) J ≠ 0 := by
    rw [plucker_mul, plucker, chart_rows, det_one, mul_one]
    exact hd
  have hs := (normalizedBasis_span hj).trans (spanCols_mul _ hd)
  rw [chartInverse, normalizedBasis_unique (normalizedBasis_rows hj) (chart_rows I J x) hs,
    readChart_chart]
  exact ⟨hj,rfl⟩

theorem chart_inverse_right (ha : AdjacentChart I J) {Y : Mat ℂ N m} (hy : InSchubert Y I)
    (hj : plucker Y J ≠ 0) : spanCols (chart I J (chartInverse I J Y)) = spanCols Y := by
  obtain ⟨x,hx⟩ := chart_of_minor ha hy hj
  rw [chartInverse, ← hx, readChart_chart, hx, normalizedBasis_span hj]

/-- Every point admits a regular chart. This includes adjacent pivots for
the hyperplane degeneration used in the recursion. -/
@[expose] def RegularSections (I : Pivot m N) (H : Forms ℂ m N k) : Prop :=
  ∀ W ∈ schubertSections I H, ∃ J, AdjacentChart I J ∧ ∃ x : Free I J → ℂ,
    spanCols (chart I J x) = W.val ∧ chartEq I J H x = 0 ∧
    Function.Bijective (fderiv ℂ (chartEq I J H) x)

theorem regular_of_simple (h : simpleSection I H) : RegularSections I H :=
  fun W hw => ⟨I, adjacent_self _, h W hw⟩

@[expose] def IsBranch (I : Pivot m N) (H : Forms ℂ m N k) (W : Planes ℂ m N)
    (Y : Forms ℂ m N k → Mat ℂ N m) : Prop :=
  spanCols (Y H) = W.val ∧ ContinuousAt Y H ∧ (∀ K, InSchubert (Y K) I) ∧
  (∀ᶠ K in 𝓝 H, equations K (Y K) = 0) ∧
  ∀ Z : Mat ℂ N m, Frame Z → spanCols Z = W.val →
    ∀ᶠ u : Forms ℂ m N k × Mat ℂ N m in 𝓝 (H,Z),
      InSchubert u.2 I → equations u.1 u.2 = 0 → spanCols u.2 = spanCols (Y u.1)

theorem branch_exists (h : RegularSections I H) {W : Planes ℂ m N}
    (hw : W ∈ schubertSections I H) : ∃ Y, IsBranch I H W Y := by
  obtain ⟨J,ha,x,hx,h0,hd⟩ := h W hw
  obtain ⟨g,hg,hc,he,hu⟩ := implicit_simple (f := chartEq I J) (joint_smooth _ _ _) h0 hd
  refine ⟨fun K => chart I J (g K), by simp only [hg,hx],
    (continuous_chart I J).continuousAt.comp hc, fun K => chart_schubert ha.1 _, he, ?_⟩
  intro Z hz hZ
  obtain ⟨hj,hi⟩ := chart_inverse_of_span x hz (hZ.trans hx.symm)
  have ht : Tendsto (fun u : Forms ℂ m N k × Mat ℂ N m => (u.1,chartInverse I J u.2))
      (𝓝 (H,Z)) (𝓝 (H,x)) := by
    rw [← hi]
    have hf : Tendsto Prod.fst (𝓝 (H,Z)) (𝓝 H) := continuous_fst.continuousAt
    have hs : Tendsto Prod.snd (𝓝 (H,Z)) (𝓝 Z) := continuous_snd.continuousAt
    exact hf.prodMk_nhds ((chartInverse_at (I := I) hj).tendsto.comp hs)
  have hp : ∀ᶠ u : Forms ℂ m N k × Mat ℂ N m in 𝓝 (H,Z), plucker u.2 J ≠ 0 :=
    ((continuous_plucker J).comp continuous_snd).continuousAt.eventually_ne hj
  filter_upwards [ht.eventually hu, hp] with u hu' hp' hs he'
  have eq := chart_inverse_right ha hs hp'
  have hh := hu' ((equations_equiv u.1 hs.1 eq).mpr he')
  change chartInverse I J u.2 = g u.1 at hh
  rw [← hh, eq]

end Degree
end CriticalFeedback
