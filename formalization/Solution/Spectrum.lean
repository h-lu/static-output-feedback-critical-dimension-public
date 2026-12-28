module

public import Support.Model
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Spectral abscissa of a real matrix

At a lower threshold, evaluate nearby characteristic polynomials at a rightmost
root of the original polynomial. If all new roots were to the left of the
threshold, the product of their distances would be bounded away from zero.
This also works at multiple eigenvalues. The upper estimate uses upper
hemicontinuity of the spectrum in the complex matrix algebra.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback
variable {n m p : ℕ}

theorem spectrum_iff_eval (L : Mat ℝ n n) (z : ℂ) :
    z ∈ complexSpectrum L ↔ L.charpoly.eval₂ Complex.ofRealHom z = 0 := by
  change z ∈ spectrum ℂ (L.map Complex.ofRealHom) ↔ _
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, charpoly_map, eval_map]

theorem spectrum_iff_vector (L : Mat ℝ n n) (z : ℂ) :
    z ∈ complexSpectrum L ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (L.map Complex.ofReal).mulVec v = z • v := by
  rw [complexSpectrum, ← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
    exact ⟨v, hn, Module.End.mem_eigenspace_iff.mp hv⟩
  · rintro ⟨v, hn, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨Module.End.mem_eigenspace_iff.mpr hv, hn⟩

theorem greatest_abscissa (hn : 0 < n) (L : Mat ℝ n n) :
    IsGreatest (Complex.re '' complexSpectrum L) (abscissa hn L) := by
  have := Fin.pos_iff_nonempty.mp hn
  let s := Complex.re '' complexSpectrum L
  have hf : s.Finite := (Matrix.finite_spectrum (L.map Complex.ofReal)).image _
  have hne : s.Nonempty := Set.Nonempty.image _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (L.map Complex.ofReal))
  unfold abscissa
  simpa only [Set.Finite.coe_toFinset, s] using
    hf.toFinset.isGreatest_max' (hf.toFinset_nonempty.mpr hne)

theorem re_le_abscissa (hn : 0 < n) {L : Mat ℝ n n} {z : ℂ}
    (hz : z ∈ complexSpectrum L) : z.re ≤ abscissa hn L :=
  (greatest_abscissa hn L).2 (Set.mem_image_of_mem _ hz)

theorem abscissa_gt (hn : 0 < n) (L : Mat ℝ n n) (M : ℝ) :
    abscissa hn L > M ↔ ∃ z ∈ complexSpectrum L, M < z.re := by
  constructor
  · obtain ⟨z, hz, he⟩ := (greatest_abscissa hn L).1
    exact fun h => ⟨z, hz, he.symm ▸ h⟩
  · rintro ⟨z, hz, h⟩
    exact h.trans_le (re_le_abscissa hn hz)

theorem spectralModel : SpectralModel := by
  intro n hn L
  have := Fin.pos_iff_nonempty.mp hn
  refine ⟨?_, L.charpoly_monic, by simp, Matrix.finite_spectrum _,
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _,
    greatest_abscissa hn L, fun z => ⟨spectrum_iff_eval L z, spectrum_iff_vector L z⟩,
    abscissa_gt hn L⟩
  rw [charpoly, charmatrix, scalar_apply, smul_one_eq_diagonal]
  rfl

/-- A quantitative form of persistence of a root for monic polynomials. -/
theorem eval_norm_lower (P : CPoly) (hP : P.Monic) (z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hd : ∀ w, P.IsRoot w → r ≤ ‖z-w‖) : r ^ P.natDegree ≤ ‖P.eval z‖ := by
  have h := IsAlgClosed.splits P
  rw [h.eval_eq_prod_roots, hP.leadingCoeff, one_mul, Multiset.norm_prod, Multiset.map_map,
    h.natDegree_eq_card_roots, ← Multiset.prod_replicate, ← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hr)
    (fun w hw => hd w ((mem_roots hP.ne_zero).mp hw))

theorem continuous_complexify :
    Continuous (fun L : Mat ℝ n n => L.map Complex.ofReal) :=
  continuous_id.matrix_map Complex.continuous_ofReal

open scoped Matrix.Norms.Operator in
theorem continuous_abscissa (hn : 0 < n) : Continuous (abscissa hn) := by
  refine continuous_iff_continuousAt.mpr fun L => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨z, hz, haz⟩ := (abscissa_gt hn L a).mp ha
    have hc : Continuous (fun A : Mat ℝ n n =>
        ‖(A.map Complex.ofReal).charpoly.eval z‖) := by
      simp_rw [eval_charpoly]
      exact (continuous_const.sub continuous_complexify).matrix_det.norm
    have h0 : ‖(L.map Complex.ofReal).charpoly.eval z‖ < (z.re - a)^n := by
      rw [IsRoot.def.mp (mem_spectrum_iff_isRoot_charpoly.mp hz), norm_zero]
      exact pow_pos (sub_pos.mpr haz) n
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with A hA
    by_contra! h
    apply hA.not_ge
    let P := (A.map Complex.ofReal).charpoly
    have hp : P.natDegree = n := by simp [P]
    conv => lhs; rw [← hp]
    refine eval_norm_lower P (charpoly_monic _) z _ (sub_nonneg.mpr haz.le) ?_
    intro w hw
    have hw' : w ∈ complexSpectrum A := mem_spectrum_iff_isRoot_charpoly.mpr hw
    exact (sub_le_sub_left ((re_le_abscissa hn hw').trans h) _).trans
      (Complex.re_le_norm (z - w))
  · intro b hb
    have hu := upperHemicontinuousAt_iff_forall_isOpen.mp
      ((upperHemicontinuous_spectrum ℂ (Mat ℂ n n)) (L.map Complex.ofReal))
      {w : ℂ | w.re < b} (isOpen_lt Complex.continuous_re continuous_const)
      (fun _ hw => (re_le_abscissa hn (L := L) hw).trans_lt hb)
    filter_upwards [(continuous_complexify.tendsto L).eventually hu] with A hA
    obtain ⟨w, hw, he⟩ := (greatest_abscissa hn A).1
    exact he ▸ (show w.re < b from hA hw)

theorem continuous_closedLoop :
    Continuous (fun x : Plant m p × Gain m p => closedLoop x.1 x.2) :=
  continuous_fst.fst.add
    ((continuous_fst.snd.fst.matrix_mul continuous_snd).matrix_mul continuous_fst.snd.snd)

theorem continuous_feedback (hm : 0 < m) (hp : 0 < p) :
    Continuous (fun x : Plant m p × Gain m p =>
      abscissa (Nat.mul_pos hm hp) (closedLoop x.1 x.2)) :=
  (continuous_abscissa _).comp continuous_closedLoop

theorem isOpen_fixed_gain (hm : 0 < m) (hp : 0 < p) (K : Gain m p) :
    IsOpen {S : Plant m p | abscissa (Nat.mul_pos hm hp) (closedLoop S K) < 0} := by
  have hc := (continuous_feedback hm hp).comp
    ((continuous_id : Continuous (fun S : Plant m p => S)).prodMk (continuous_const (y := K)))
  exact isOpen_lt hc continuous_const

theorem isOpen_stabilizable (hm : 0 < m) (hp : 0 < p) :
    IsOpen (stabilizable m p hm hp) := by
  simp only [stabilizable, Set.ofPred_exists]
  exact isOpen_iUnion (isOpen_fixed_gain hm hp)

theorem tendsto_mat_iff {r c : ℕ} {α : Type} [TopologicalSpace α] {ι : Type}
    {l : Filter ι} {A : ι → Mat α r c} {B : Mat α r c} :
    Tendsto A l (𝓝 B) ↔ ∀ i j, Tendsto (fun k => A k i j) l (𝓝 (B i j)) := by
  have h : ∀ (f : ι → Fin r → Fin c → α) (g : Fin r → Fin c → α),
      Tendsto f l (𝓝 g) ↔ ∀ i j, Tendsto (fun k => f k i j) l (𝓝 (g i j)) := by
    intros
    simp only [tendsto_pi_nhds]
  exact h (fun k => Matrix.of.symm (A k)) (Matrix.of.symm B)

theorem plantTopology : PlantTopology := by
  intro m p hm hp
  refine ⟨?_, continuous_feedback hm hp, isOpen_fixed_gain hm hp, isOpen_stabilizable hm hp⟩
  intro S T
  rw [Prod.tendsto_iff, Prod.tendsto_iff, tendsto_mat_iff, tendsto_mat_iff, tendsto_mat_iff]

end CriticalFeedback
