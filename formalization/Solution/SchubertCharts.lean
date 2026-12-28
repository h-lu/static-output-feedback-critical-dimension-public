module

public import Solution.Echelon
public import Solution.Graph
public import Solution.Descent

/-!
# Density of each Schubert cell in its Schubert variety

In a basis adapted to the actual pivots, perturb all columns towards the
desired coordinate plane simultaneously. The allowed support is preserved.
The distinguished minor is nonzero away from the finite root set of a
monic characteristic polynomial. We transport the perturbation back to the
original basis, proving closure in the ambient frame space.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical

namespace CriticalFeedback.Degree
variable {m N : ℕ} {I J : Pivot m N} {Y : Mat ℂ N m}

theorem cell_closure (h : InSchubert Y I) : Y ∈ closure {Z | Pivots Z I} := by
  obtain ⟨K,hk,hs,_⟩ := highest_pivot h.1
  let B := Y.submatrix K.val id
  have hb : B.det ≠ 0 := hk
  let A := normalizedBasis Y K.val
  let E := chart I I 0
  have he : E.submatrix I.val id = 1 := chart_rows _ _ _
  have ha : A * B = Y := by
    rw [show A = Y * B⁻¹ from rfl, Matrix.mul_assoc, nonsing_inv_mul B
      (isUnit_iff_ne_zero.mpr hb), Matrix.mul_one]
  have hu : Supported I A := fun i j hij => hs i j ((h.2 K hk j).trans_lt hij)
  let Z : ℂ → Mat ℂ N m := fun t => t • E + A
  have ht : Tendsto (fun t => Z t * B) (𝓝[≠] (0 : ℂ)) (𝓝 Y) := by
    have hc : Continuous (fun t => Z t * B) :=
      ((continuous_id.smul continuous_const).add continuous_const).matrix_mul continuous_const
    simpa only [Z, zero_smul, zero_add, ha] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  apply mem_closure_of_tendsto ht
  have ht' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), plucker (Z t) I ≠ 0 := by
    filter_upwards [eventually_eval_ne (-(A.submatrix I.val id)).charpoly_monic.ne_zero 0] with t ht
    rw [Matrix.eval_charpoly, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal] at ht
    change (t • E.submatrix I.val id + A.submatrix I.val id).det ≠ 0
    rwa [he]
  filter_upwards [ht'] with t ht
  have hz : Supported I (Z t) := by
    intro i j hij
    have hz' : E i j = 0 := chart_supported (Below.refl I) _ i j hij
    simp [Z, hu i j hij, hz']
  exact Pivots.mul ⟨ht, fun _ => hz.below⟩ hb

theorem chart_of_minor (ha : AdjacentChart I J) (h : InSchubert Y I)
    (hj : plucker Y J ≠ 0) :
    ∃ x : Free I J → ℂ, chart I J x = normalizedBasis Y J.val :=
  ⟨_, chart_eq_of_schubert ha (normalizedBasis_rows hj)
    (h.mul (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hj)).ne_zero)⟩

theorem chart_of_pivots (h : Pivots Y I) :
    ∃ x : Free I I → ℂ, spanCols (chart I I x) = spanCols Y := by
  obtain ⟨x,hx⟩ := chart_of_minor (adjacent_self _) h.inSchubert h.1
  exact ⟨x, by rw [hx, normalizedBasis_span h.1]⟩

theorem schubertCharts : SchubertCharts := by
  intro m N _ _
  refine ⟨fun _ => pivots_exists_unique, fun I =>
    ⟨card_free (adjacent_self I), fun _ => cell_closure, ?_, fun _ => schubert_boundary,
      fun J h => ⟨fun _ => schubert_iff_chart h.adjacent, cover_coordinate h⟩⟩⟩
  intro Y _ he
  rw [← schubert_iff_chart (adjacent_self _) he]
  exact ⟨Pivots.inSchubert, fun h => ⟨by rw [plucker, he, det_one]; exact one_ne_zero, h.2⟩⟩

end CriticalFeedback.Degree
