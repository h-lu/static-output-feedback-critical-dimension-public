module

public import Solution.StackRank

/-! # Degree bounds retained by the normalized exterior vector -/

public section
noncomputable section
open Finset Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

variable {N m k l : ℕ} {d : Size} {q c ε : ℝ}

theorem grade_le_L (hd : d.valid) {x η : ℤ} (h : 0 ≤ η) : gradeBound d x η ≤ d.L := by
  have he := hd.2.2.1
  have hu : 0 ≤ x*(2*x-(1+d.e)) := by
    by_cases hx : 0 ≤ x
    · rcases hx.eq_or_lt with rfl|hx
      · simp
      exact mul_nonneg hx.le (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [gradeBound]
  linarith

theorem blade_slot (H : Generators m) (f : Fin m → Bool) (r : Fin m → Fin N) :
    blade (fullStack N q c ε H) (fun i => slot (f i) (r i)) =
      (selected q c ε H f (fun i => (r i).val)).det := by
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact slot_entry _ _ _ _

theorem blade_grade (hd : d.valid) (H : Generators d.m) (hh : paired d.D d.dG H)
    (I : Fin d.m → Fin (d.N+d.N)) :
    (blade (fullStack d.N q c ε H) I).natDegree ≤ d.L := by
  choose f r hr using fun i => slot_surj (I i)
  rw [funext hr,blade_slot]
  by_cases he : (selected q c ε H f (fun i => (r i).val)).det = 0
  · simp [he]
  obtain ⟨h₁,h₂⟩ := selected_inj he
  have ht := lower_both f _ h₁ h₂ rfl rfl
  exact grade_nat.mp ((selected_grade q c ε hd hh.1 hh.2.1 f _ rfl rfl).mono
    (grade_le_L hd (by omega)))

theorem grade.limit {ι : Type} {u : ι → RPoly} {l : Filter ι} [l.NeBot]
    {g : RPoly} {a : ℤ} (h : CoeffTendsto l u g) (hg : ∀ᶠ i in l, grade a (u i)) :
    grade a g := by
  by_cases he : a < g.natDegree
  · left
    have ht : Tendsto (fun i => (u i).coeff g.natDegree) l (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hg] with i hi
      rcases hi with e|e
      · rw [e,coeff_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega : (u i).natDegree < g.natDegree)).symm
    exact leadingCoeff_eq_zero.mp (tendsto_nhds_unique (h _) ht)
  exact Or.inr (not_lt.mp he)

theorem grade.scale {g : RPoly} {a : ℤ} (h : grade a g) (v : ℝ) : grade a (C v*g) :=
  (grade.const v |>.mul h).mono (by omega)

theorem stackLimit.grade {e : ℕ → ℝ} {H : ℕ → Generators d.m}
    {ω : Blade (d.N+d.N) d.m} (h : stackLimit d q c e H ω)
    (hd : d.valid) (hh : ∀ i, paired d.D d.dG (H i))
    (f : Fin d.m → Bool) (r : Fin d.m → Fin d.N)
    (hk : (front f).card = k) (hl : (back f).card = l) :
    Dilation.grade (gradeBound d ((k:ℤ)-d.a)
      ((∑ i, (r i).val : ℕ) - (ν k l:ℤ))) (ω (fun i => slot (f i) (r i))) := by
  apply Dilation.grade.limit (h _).coeffs
  refine Eventually.of_forall fun i => Dilation.grade.scale ?_ _
  rw [blade_slot]
  exact selected_grade _ _ _ hd (hh i).1 (hh i).2.1 _ _ hk hl

theorem exterior_subseq (hd : d.valid) (hq : validQ q) (c : ℝ) {e : ℕ → ℝ}
    {H : ℕ → Generators d.m} (hh : ∀ i, 0 < e i ∧ paired d.D d.dG (H i)) :
    ∃ (ψ : ℕ → ℕ) (ω : Blade (d.N+d.N) d.m), StrictMono ψ ∧
      stackLimit d q c (e ∘ ψ) (H ∘ ψ) ω ∧ mass ω = 1 :=
  blade_compact (fun i => blade (fullStack d.N q c (e i) (H i)))
    (fun i => blade_grade hd _ (hh i).2)
    (fun i => (stackRank d hd q c _ _ hq (hh i).1 (hh i).2).2.1.ne')

end CriticalFeedback.Dilation
