module

public import Solution.Graph
public import Solution.Plant

/-!
# A disk estimate uniform over all real feedback gains

Removing a complex linear factor bounds the sum of the coefficient norms
by the old sum times one plus the modulus of the root. After dividing by
the modulus of the new constant term, the multiplier is at most 1 + 1/R.
No step requires the degree to be the full bound. Compactness is applied
to normalized frames, including the entire boundary of the graph cell.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology Finset

namespace CriticalFeedback
variable {m p n : ℕ}

theorem linear_factor_sum (g : CPoly) (a : ℂ) (hg : g.natDegree ≤ n) :
    ∑ i ∈ range (n+2), ‖((X - C a) * g).coeff i‖ ≤
      (1 + ‖a‖) * ∑ i ∈ range (n+1), ‖g.coeff i‖ := by
  have h0 : ‖((X - C a) * g).coeff 0‖ = ‖a‖ * ‖g.coeff 0‖ := by
    simp [coeff_zero_eq_eval_zero]
  have hs : ∑ i ∈ range (n+1), ‖g.coeff (i+1)‖ + ‖g.coeff 0‖ =
      ∑ i ∈ range (n+1), ‖g.coeff i‖ := by
    rw [← Finset.sum_range_succ' (fun i => ‖g.coeff i‖), Finset.sum_range_succ _ (n+1),
      coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n+1), norm_zero, add_zero]
  rw [Finset.sum_range_succ' _ (n+1), h0]
  calc
    _ ≤ ∑ i ∈ range (n+1), (‖g.coeff i‖ + ‖a‖ * ‖g.coeff (i+1)‖) +
        ‖a‖ * ‖g.coeff 0‖ := by
      apply add_le_add_left
      refine Finset.sum_le_sum fun i _ => ?_
      rw [coeff_X_sub_C_mul, ← norm_mul]
      exact norm_sub_le _ _
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, add_assoc, ← mul_add, hs, add_mul, one_mul]

theorem zero_free_coeff_sum {R : ℝ} (hR : 0 < R) (f : CPoly)
    (hd : f.natDegree ≤ n) (hz : ∀ z : ℂ, ‖z‖ ≤ R → f.eval z ≠ 0) :
    ∑ i ∈ range (n+1), ‖f.coeff i‖ ≤ ‖f.coeff 0‖ * (1 + 1/R)^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    by_cases hn : f.natDegree ≤ n
    · rw [sum_range_succ _ (n+1), coeff_eq_zero_of_natDegree_lt
        (by omega : f.natDegree < n+1), norm_zero, add_zero, pow_succ, ← mul_assoc]
      exact (ih f hn hz).trans (le_mul_of_one_le_right (by positivity) (by simp [hR.le]))
    have hpos : 0 < f.natDegree := by omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (natDegree_pos_iff_degree_pos.mp hpos).ne'
    have har : R < ‖a‖ := lt_of_not_ge (fun h => hz a h ha)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hg : g ≠ 0 := by
      rintro rfl
      simp at hpos
    rw [natDegree_mul (X_sub_C_ne_zero a) hg, natDegree_X_sub_C] at hd
    have hgd : g.natDegree ≤ n := by omega
    have hgz : ∀ z : ℂ, ‖z‖ ≤ R → g.eval z ≠ 0 := by
      intro z hzr he
      apply hz z hzr
      rw [eval_mul, he, mul_zero]
    have hf : 1 + ‖a‖ ≤ ‖a‖ * (1 + 1/R) := by
      rw [mul_add, mul_one, mul_one_div, add_comm]
      exact add_le_add_right ((one_le_div hR).mpr har.le) _
    have he : ‖((X - C a) * g).coeff 0‖ = ‖a‖ * ‖g.coeff 0‖ := by
      simp [coeff_zero_eq_eval_zero]
    calc
      _ ≤ _ := linear_factor_sum g a hgd
      _ ≤ ‖a‖ * (1+1/R) * (‖g.coeff 0‖ * (1+1/R)^n) :=
        mul_le_mul hf (ih g hgd hgz) (by positivity) (by positivity)
      _ = _ := by rw [he, pow_succ]; ring

theorem diskEstimate : DiskEstimate := by
  intro n L R f hr hd hL hz
  have h := zero_free_coeff_sum hr (f.map Complex.ofRealHom) (natDegree_map_le.trans hd)
    (fun z hzr he => hz ⟨z, hzr, by rwa [← eval_map]⟩)
  simp only [coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at h
  rw [sum_range_succ'] at h
  calc
    _ ≤ ∑ i ∈ range n, |f.coeff (i+1)| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      simpa only [sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg (s := range n)
        (f := fun i => |f.coeff (i+1)|) (fun _ _ => abs_nonneg _))
    _ ≤ |f.coeff 0| * ((1 + 1/R)^n - 1) := by rw [mul_sub, mul_one]; exact le_sub_iff_add_le.mpr h
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr (one_le_pow₀ (by simp [hr.le])))

theorem positiveNorm_pos {f : RPoly} (hd : f.natDegree ≤ n) (h : 0 < f.natDegree) :
    0 < positiveNorm n f := by
  have hn : f ≠ 0 := by rintro rfl; simp at h
  apply Real.sqrt_pos_of_pos
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨f.natDegree - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel h, coeff_natDegree]
  exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hn)

theorem continuous_positiveNorm {X : Type} [TopologicalSpace X] {f : X → RPoly}
    (hc : CoeffContinuous f) (n : ℕ) :
    Continuous (fun x => positiveNorm n (f x)) :=
  (continuous_finsetSum _ fun i _ => (hc (i+1)).pow 2).sqrt

theorem radius_exists (n : ℕ) (L : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ L * ((1 + 1/R)^n - 1) < c := by
  have ht : Tendsto (fun R : ℝ => L * ((1 + 1/R)^n - 1)) atTop (𝓝 0) := by
    simpa only [one_div, add_zero, one_pow, sub_self, mul_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero (𝕜 := ℝ))).pow n |>.sub_const 1 |>.const_mul L)
  exact ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually_lt_const hc)).exists

/-- A strict pair of continuous bounds can be chosen on a product
of a neighborhood of a point with an entire compact parameter set. -/
theorem compact_bounds {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set Y} (hs : IsCompact s) (hs' : s.Nonempty) {x : X} {f g : X × Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ y ∈ s, 0 < f (x,y))
    (hg' : ∀ y ∈ s, 0 ≤ g (x,y)) :
    ∃ (U : Set X) (c L : ℝ), x ∈ U ∧ IsOpen U ∧ 0 < c ∧ 0 ≤ L ∧
      ∀ a ∈ U, ∀ y ∈ s, c ≤ f (a,y) ∧ g (a,y) ≤ L := by
  obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn (f := fun a => f (x,a)) hs'
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨z, hz, hmax⟩ := hs.exists_isMaxOn (f := fun a => g (x,a)) hs'
    (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
  let c := f (x,y) / 2
  let L := g (x,z) + 1
  have hc : 0 < c := half_pos (hp y hy)
  have hl : 0 ≤ L := add_nonneg (hg' z hz) zero_le_one
  have ho : IsOpen {u | c < f u ∧ g u < L} :=
    (isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const)
  have hb : ({x} : Set X) ×ˢ s ⊆ {u | c < f u ∧ g u < L} := by
    rintro ⟨a,b⟩ ⟨(rfl : a = x), hb⟩
    exact ⟨(half_lt_self (hp y hy)).trans_le (hmin hb), (hmax hb).trans_lt (lt_add_one _)⟩
  obtain ⟨U, V, hu, _, hx, hv, h⟩ := generalized_tube_lemma isCompact_singleton hs ho hb
  refine ⟨U, c, L, hx rfl, hu, hc, hl, ?_⟩
  intro a ha b hb
  have hv' := h (show (a,b) ∈ U ×ˢ V from ⟨ha, hv hb⟩)
  exact ⟨hv'.1.le, hv'.2.le⟩

theorem stiefel_nonempty (m p : ℕ) : (stiefel m (m+p)).Nonempty := by
  obtain ⟨D, _, hd⟩ := normalize_real (frame_graph (0 : Gain m p))
  exact ⟨_, hd⟩

theorem spectrum_disk_of_frames {R : ℝ} {S : Plant m p}
    (h : ∀ Y ∈ stiefel m (m+p), HasDiskRoot R (extended S Y)) (K : Gain m p) :
    ∃ z ∈ complexSpectrum (closedLoop S K), ‖z‖ ≤ R := by
  obtain ⟨D, hd, hy⟩ := normalize_real (frame_graph K)
  obtain ⟨z, hz, he⟩ := h _ hy
  refine ⟨z, (spectrum_iff_eval _ _).mpr ?_, hz⟩
  rw [extended_mul, extended_graph, eval₂_mul, eval₂_C] at he
  exact (mul_eq_zero.mp he).resolve_left (by simpa using hd)

theorem uniformDisk : UniformDisk := by
  intro m p _ _ S₀ h
  let f := fun x : Plant m p × BasisMat ℝ m p => positiveNorm (m*p) (extended x.1 x.2)
  let g := fun x : Plant m p × BasisMat ℝ m p => |(extended x.1 x.2).coeff 0|
  have hf : Continuous f := continuous_positiveNorm continuous_extended _
  have hg : Continuous g := (continuous_extended 0).abs
  obtain ⟨U, c, L, hu, ho, hc, hl, hb⟩ := compact_bounds compact_stiefel (stiefel_nonempty m p)
    (x := S₀) hf hg
    (fun Y hy => positiveNorm_pos (extended_degree _ _).1 (h Y (stiefel_frame hy)))
    (fun _ _ => abs_nonneg _)
  obtain ⟨R, hr, he⟩ := radius_exists (m*p) L hc
  refine ⟨U, c, L, R, hu, ho, hc, hl, hr, he, ?_⟩
  intro S hs
  have hroot : ∀ Y ∈ stiefel m (m+p), HasDiskRoot R (extended S Y) := by
    intro Y hy
    obtain ⟨hyc, hyl⟩ := hb S hs Y hy
    by_contra hn
    exact he.not_ge (hyc.trans (diskEstimate _ L R _ hr (extended_degree _ _).1 hyl hn))
  exact ⟨fun Y hy => ⟨(hb S hs Y hy).1, (hb S hs Y hy).2, hroot Y hy⟩, spectrum_disk_of_frames hroot⟩

theorem margin_of_extended_degree (hm : 0 < m) (hp : 0 < p) (S₀ : Plant m p)
    (h : ∀ Y : BasisMat ℝ m p, Frame Y → 0 < (extended S₀ Y).natDegree) :
    Margin m p hm hp := by
  obtain ⟨U, _, _, R, hu, ho, _, _, hr, _, hU⟩ := uniformDisk m p hm hp S₀ h
  intro M hM
  exact ⟨_, shiftMargin m p hm hp U R ⟨_, hu⟩ ho hr (fun S hs => (hU S hs).2) M hM⟩

end CriticalFeedback
