module

public import Solution.SampleQuotients

/-! # Full coefficient rank along samples realizing both given limits -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {s : Lists} {H : Generators s.n} {q ε : ℝ} {x : Sample s} {n d : ℕ}

@[expose] def pathRow (F G : Vec n) (t : ℝ) : Vec n := F + scaleV (C t) (G-F)

theorem pathRow_grade {F G : Vec n} (hf : gradeV d F) (hg : gradeV d G) (t : ℝ) :
    gradeV d (pathRow F G t) :=
  fun i => (hf i).add (((hg i).sub (hf i)).scale t)

theorem pathRow_coeff (F G : Vec n) (j : Fin n) : pathCoeffs fun t => pathRow F G t j := by
  intro k
  simp only [pathRow,Pi.add_apply,scaleV,coeff_add,coeff_C_mul]
  exact (polynomialPath.const _).add (polynomialPath.variable_path.mul (polynomialPath.const _))

@[expose] def joinRows (s : Lists) (H : Generators s.n) (t : ℝ) : Generators s.n :=
  ⟨pathRow H.F (overlap s).F t,pathRow H.G (overlap s).G t⟩

@[simp] theorem join_zero (H : Generators s.n) : joinRows s H 0 = H := by
  have he (F G : Vec s.n) : pathRow F G 0 = F := by funext i;simp [pathRow,scaleV]
  simp [joinRows,he]

@[simp] theorem join_one (H : Generators s.n) : joinRows s H 1 = overlap s := by
  have he (F G : Vec s.n) : pathRow F G 1 = G := by funext i;simp [pathRow,scaleV]
  simp [joinRows,he]

theorem pair_path {Y : ℝ → Generators n} {a b : ℕ}
    (hf : ∀ j, pathCoeffs fun t => (Y t).F j) (hg : ∀ j, pathCoeffs fun t => (Y t).G j)
    (hF : ∀ t, gradeV a (Y t).F) (hG : ∀ t, gradeV b (Y t).G)
    (hy : paired a b (Y 0)) : ∀ᶠ t in 𝓝[≠] (0:ℝ), paired a b (Y t) := by
  let A t := stack (coefficients a (Y t).F) (coefficients b (Y t).G)
  have ha : ∀ i j, polynomialPath fun t => A t i j := by
    intro i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i =>
      simp only [A,stack,submatrix_apply,Equiv.symm_apply_apply]
      exact hf j i.val
    | inr i =>
      simp only [A,stack,submatrix_apply,Equiv.symm_apply_apply]
      exact hg j i.val
  exact (polynomialPath.frame (Y := A) ha (x := 0) hy.2.2).mono fun t ht => ⟨hF t,hG t,ht⟩

theorem pathCoeffs.close {u : ℝ → RPoly} {p : RPoly} (h : pathCoeffs u)
    (he : u 0 = p) (hp : grade d p) (hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), grade d (u t)) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j, |(u t).coeff j - p.coeff j| < ε := by
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j ∈ Set.Iic d, |(u t).coeff j - p.coeff j| < ε := by
    refine (eventually_all_finite (Set.finite_Iic d)).mpr fun j _ => ?_
    have hv : Tendsto (fun t => (u t).coeff j) (𝓝[≠] (0:ℝ)) (𝓝 (p.coeff j)) := by
      rw [← he]
      exact ((h j).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hv ε hε
  filter_upwards [hu,ht] with t hu' ht' j
  rcases le_or_gt j d with hj|hj
  · exact ht' j hj
  rw [coeff_eq_zero_of_natDegree_lt ((grade_nat.mp hu').trans_lt hj),
    coeff_eq_zero_of_natDegree_lt ((grade_nat.mp hp).trans_lt hj),sub_zero,abs_zero]
  exact hε

theorem sampleAt.frame (hx : sampleAt s q x) (hs : s.valid)
    (hf : Frame (coefficients (s.h+s.pow) (rawU s q x.rows))) :
    Frame (coefficients s.h (covector s q x)) := by
  rw [coefficient_frame (hx.Ugrade hs)]
  rw [coefficient_frame (rawU_grade hs hx.1.1 hx.1.2.1)] at hf
  intro v hv
  apply hf v
  have he := hx.apply (constV v)
  rw [hv,mul_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (C_ne_zero.mpr hx.2.1)
  rw [show applyV (rawU s q x.rows) (constV v) = common s q x.rows (constV v) from
    (base_expansion (o := 0) (q := q) (H := x.rows) _ (rfl : s.n = s.f+s.g+1)).symm]
  exact hz

theorem sampleAt.perturb (hx : sampleAt s q x) (hs : s.valid)
    (hq : validQ q) (hε : 0 < ε) :
    ∃ y : Sample s, sampleAt s q y ∧ Frame (coefficients s.h (covector s q y)) ∧
      (∀ j, |y.J.coeff j - x.J.coeff j| < ε) ∧ (∀ j, |y.W.coeff j - x.W.coeff j| < ε) := by
  let Y := joinRows s x.rows
  let y t := makeSample s q (Y t) x.σ x.α x.β
  have he : y 0 = x := by simp [y,Y,hx.make]
  have hf (j) : pathCoeffs fun t => (Y t).F j := pathRow_coeff _ _ _
  have hg (j) : pathCoeffs fun t => (Y t).G j := pathRow_coeff _ _ _
  have hF (t) : gradeV s.dF (Y t).F := pathRow_grade hx.1.1 (overlap_grades hs).1 _
  have hG (t) : gradeV s.dG (Y t).G := pathRow_grade hx.1.2.1 (overlap_grades hs).2 _
  have hy : ∀ᶠ t in 𝓝[≠] (0:ℝ), sampleAt s q (y t) :=
    (pair_path hf hg hF hG (by simpa [Y] using hx.1)).mono fun _ hh =>
      makeSample_at q hh hx.2.1 hx.2.2.1 hx.2.2.2.1
  have hj : pathCoeffs fun t => (y t).J :=
    (pathCoeffs.const _).mul ((pathCoeffs.common (H := Y) hf hg (Y := fun t => step q (Y t).F s.f)
      (pathCoeffs.step hf q s.f)).quotient (fun t => common_F_dvd q (hF t) (hG t)))
  have hw : pathCoeffs fun t => (y t).W :=
    (pathCoeffs.const _).mul ((pathCoeffs.common (H := Y) hf hg (Y := fun t => step q (Y t).G s.g)
      (pathCoeffs.step hg q s.g)).quotient (fun t => common_G_dvd q (hF t) (hG t)))
  let A t := coefficients (s.h+s.pow) (rawU s q (Y t))
  have ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), Frame (A t) := by
    apply polynomialPath.frame (Y := A) _ (x := 1) (by simpa [A,Y] using overlap_frame hs hq)
    intro i j
    exact pathCoeffs.common (H := Y) (q := q) (Y := fun _ => unitV j) hf hg
      (fun _ => pathCoeffs.const _) i.val
  have h₁ := hj.close (congrArg Sample.J he) (hx.Jgrade hs) (hy.mono fun t ht => ht.Jgrade hs) hε
  have h₂ := hw.close (congrArg Sample.W he) (hx.Wgrade hs) (hy.mono fun t ht => ht.Wgrade hs) hε
  obtain ⟨t,ht,hr,h₁',h₂'⟩ := (hy.and (ha.and (h₁.and h₂))).exists
  exact ⟨y t,ht,ht.frame hs hr,h₁',h₂'⟩

end CriticalFeedback.Dilation
