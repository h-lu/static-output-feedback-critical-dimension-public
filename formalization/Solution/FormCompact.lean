module

public import Solution.FormLimits

/-! # Uniform separation and compactness for two polynomial forms -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n a b k : ℕ} {M N T : ℕ → Form n} {S : Form n} {j w : ℕ → RPoly}

theorem mlim_compact (h : ∀ i, gradeM a (M i))
    (hb : ∀ u v, ∃ B, ∀ᶠ i in atTop, coeffNorm (M i u v) ≤ B) :
    ∃ (φ : ℕ → ℕ) (A : Form n), StrictMono φ ∧ mlim a (fun i => M (φ i)) A := by
  choose B hB using hb
  let K := ∑ u, ∑ v, |B u v|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ψ,hψ,hm⟩ := eventually_strict (eventually_all.mpr fun u => eventually_all.mpr (hB u))
  obtain ⟨φ,A,hφ,hA⟩ := compact_array (fun _ : Fin n × Fin n => a)
    (fun i uv => M (ψ i) uv.1 uv.2) (fun i uv => h _ _ _) (add_pos_of_nonneg_of_pos hk zero_lt_one)
    (by
      rintro i ⟨u,v⟩
      apply (hm i u v).trans
      apply (le_abs_self _).trans
      apply le_add_of_le_of_nonneg _ zero_le_one
      apply (single_le_sum (f := fun v => |B u v|) (fun _ _ => abs_nonneg _) (mem_univ v)).trans
      exact single_le_sum (f := fun u => ∑ v, |B u v|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u))
  exact ⟨_,Matrix.of (fun u v => A (u,v)),hψ.comp hφ,fun u v => hA (u,v)⟩

@[expose] def separated (a b : ℕ) (j w : ℕ → RPoly) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ D H : RPoly, grade a D → grade b H →
    coeffNorm D + coeffNorm H ≤ c * coeffNorm (j i*D+w i*H)

theorem separated.of_limits {d e : ℕ} {J W : RPoly}
    (hj : PolyLimit d j J) (hw : PolyLimit e w W)
    (hJ : J ≠ 0) (hW : W ≠ 0) (hc : IsCoprime J W)
    (ha : a < W.natDegree ∨ b < J.natDegree) : separated a b j w := by
  obtain ⟨r,c,hr,hc',h⟩ := uniformSeparation J W a b hJ hW hc ha
  refine ⟨c,hc',?_⟩
  filter_upwards [hj.diff_norm.eventually (gt_mem_nhds hr),
    hw.diff_norm.eventually (gt_mem_nhds hr)] with i hi hi'
  exact fun D H => h _ _ D H hi hi'

theorem separated.compact (hs : separated a b j w) (hm : ∀ i, gradeM a (M i))
    (hn : ∀ i, gradeM b (N i)) (ht : mlim k T S)
    (he : ∀ i, T i = scaleM (j i) (M i) + scaleM (w i) (N i)) :
    ∃ (φ : ℕ → ℕ) (A B : Form n), StrictMono φ ∧
      mlim a (fun i => M (φ i)) A ∧ mlim b (fun i => N (φ i)) B := by
  obtain ⟨c,hc,hs⟩ := hs
  have hb (u v : Fin n) : ∃ B, ∀ᶠ i in atTop,
      coeffNorm (M i u v) + coeffNorm (N i u v) ≤ B := by
    obtain ⟨B,hB⟩ := (Converges.coeffNorm (ht u v)).bddAbove_range
    refine ⟨c*B,hs.mono fun i hi => ?_⟩
    have hh : coeffNorm (T i u v) ≤ B := hB (Set.mem_range_self i)
    rw [he] at hh
    exact (hi _ _ (hm i u v) (hn i u v)).trans (mul_le_mul_of_nonneg_left hh hc.le)
  choose B hB using hb
  obtain ⟨φ,A,hφ,hA⟩ := mlim_compact hm (fun u v => ⟨B u v,(hB u v).mono fun i hi =>
    (le_add_of_nonneg_right (coeffNorm_nonneg _)).trans hi⟩)
  obtain ⟨ψ,D,hψ,hD⟩ := mlim_compact (M := N ∘ φ) (fun i => hn _) (fun u v =>
    ⟨B u v,(hφ.tendsto_atTop.eventually (hB u v)).mono fun i hi =>
      (le_add_of_nonneg_left (coeffNorm_nonneg _)).trans hi⟩)
  exact ⟨_,A,D,hφ.comp hψ,hA.along hψ,hD⟩

end CriticalFeedback.Dilation
