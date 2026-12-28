module

public import Solution.ChartShift

/-! # The limiting plane over the rational function field -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

variable {d : Size} {q c : ℝ} {e : ℕ → ℝ} {H : ℕ → Generators d.m}
  {ω : Blade (d.N+d.N) d.m} {r : Fin d.m → Fin (d.N+d.N)}

@[expose] def beforeShift (N : ℕ) (c ε : ℝ) : Mat RF (N+N) (N+N) :=
  shiftBoth N + (algebraMap ℝ RF ε / embed (X-C c)) • (1 : Mat RF _ _)

theorem shift_lim (N : ℕ) (c : ℝ) (he : Tendsto e atTop (𝓝 0)) (i j : Fin (N+N)) :
    FracLim atTop (fun n => beforeShift N c (e n) i j) (shiftBoth N i j) := by
  simp only [beforeShift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa only [map_zero,zero_div,zero_mul,add_zero] using
    (FracLim.const atTop (shiftBoth N i j)).add (((FracLim.real he).div
      (FracLim.const _ (embed (X-C c))) (embed_ne_zero.mpr (monic_X_sub_C c).ne_zero)).mul
        (FracLim.const _ ((1 : Mat RF (N+N) (N+N)) i j)))

theorem stackLimit.shift (h : stackLimit d q c e H ω) (hr : ω r ≠ 0)
    (hd : d.valid) (hq : validQ q) (he : Tendsto e atTop (𝓝 0))
    (hh : ∀ i, 0 < e i ∧ paired d.D d.dG (H i)) :
    shiftInto q c (inChart ω r) := by
  rw [shiftInto,twist_eq hq.1.ne]
  apply image_limit h hr (fun a => by rw [← twist_eq,twist_real hq.1.ne]) (shift_lim _ _ he)
  filter_upwards [(h r).coeffs.eventually_ne hr] with i hi
  have hs := scaled_rep (fullStack d.N q c (e i) (H i))
  exact image_coord (image_le (stack_image (c := c) hd hq (hh i).1 (hh i).2)
    (hs.chart_span hi)) (hs.chart_rows hi)

theorem stackLimit.plane (h : stackLimit d q c e H ω) (hw : mass ω = 1)
    (hd : d.valid) (hq : validQ q) (he : Tendsto e atTop (𝓝 0))
    (hh : ∀ i, 0 < e i ∧ paired d.D d.dG (H i)) :
    ∃ Y : Mat RF (d.N+d.N) d.m, Frame Y ∧ represents ω 1 Y ∧ shiftInto q c Y := by
  obtain ⟨r,hr⟩ := mass_ne (hw.trans_ne one_ne_zero)
  obtain ⟨ht,hp⟩ := bladeLim.normalize h hr fun i => ⟨_,_,scaled_rep _⟩
  let D := Bridge.scaleRow d.m (embed (ω r))
  have hd' : D.det = embed (ω r) := Bridge.scaleRow_det (by have := hd.2.2.2;omega) _
  have hn : D.det ≠ 0 := hd'.trans_ne (embed_ne_zero.mpr hr)
  have hy : Frame (inChart ω r) := frame_of_submatrix (r := r) (by rw [ht,det_one];exact one_ne_zero)
  refine ⟨inChart ω r * D,hy.mul hn,?_,
    shift_span hq.1.ne (h.shift hr hd hq he hh) (spanCols_mul _ hn)⟩
  intro I
  rw [map_one,one_mul,det_submatrix_mul,hd',hp I]

theorem exteriorCompactness : ExteriorCompactness := by
  intro d hd q c ε H hq he hh
  obtain ⟨ψ,ω,hψ,h,hw⟩ := exterior_subseq hd hq c hh
  exact ⟨ψ,ω,hψ,h,hw,h.plane hw hd hq
    ((tendsto_nhdsWithin_iff.mp he).1.comp hψ.tendsto_atTop) (fun i => hh _)⟩

end CriticalFeedback.Dilation
