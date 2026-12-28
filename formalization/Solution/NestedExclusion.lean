module

public import Solution.SharpExclusion
public import Solution.DeformationLimit

/-! # Excluding the bad charts in the required order of the three limits -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem no_first (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hgen : Generic a M)
    (hr : Rule a M y χ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬∃ s, fromFirst a e y χ t s := by
  rw [← not_frequently]
  intro hf
  obtain ⟨ρ,ht,h⟩ := frequently_iff_seq_forall.mp (hf.and_eventually eventually_mem_nhdsWithin)
  choose w hw using fun i => (h i).1
  obtain ⟨_,φ,l,hφ,hi⟩ := finiteLimit a e M y χ ha hg hm hr ρ w ht
    (fun i => ⟨(h i).2,hw i⟩)
  exact hi.impossible ha hg hm hr hgen

theorem no_chart (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hgen : Generic a M)
    (hr : Rule a M y χ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ lam in 𝓝[≠] (-1:ℝ), ¬∃ V : Chart, V.ok a e y χ t lam := by
  filter_upwards [no_first ha hg hm hgen hr,fixedScale a e M y χ ha hg hm hr] with t hh he
  rw [← not_frequently]
  intro hf
  obtain ⟨lam,ht,h⟩ := frequently_iff_seq_forall.mp (hf.and_eventually (normalExclusion a ha))
  choose w hw using fun i => (h i).1
  obtain ⟨φ,s,_,hs⟩ := he.1 lam w ht (fun i => ⟨(h i).2,hw i⟩)
  exact hh ⟨s,_,_,hs⟩

theorem no_charts (ha : 1 ≤ a) (hm : Positive a M) (hgen : Generic a M) (hr : Rule a M y χ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ lam in 𝓝[≠] (-1:ℝ),
      ∀ e : Grades, e.ok a → ¬∃ V : Chart, V.ok a e y χ t lam := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k : GradeCode a, ∀ᶠ lam in 𝓝[≠] (-1:ℝ),
      (readGrade k).ok a → ¬∃ V : Chart, V.ok a (readGrade k) y χ t lam := by
    rw [eventually_all]
    intro k
    by_cases hk : (readGrade k).ok a
    · exact (no_chart ha hk hm hgen hr).mono fun _ he => he.mono fun _ h _ => h
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hh] with t ht
  filter_upwards [eventually_all.mpr ht] with lam h
  intro e hg
  obtain ⟨k,rfl⟩ := gradeCode hg
  exact h k hg

theorem nested_eventually (ha : 1 ≤ a) (hm : Positive a M) (hgen : Generic a M)
    (hr : Rule a M y χ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ lam in 𝓝[≠] (-1:ℝ), admissible a lam ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), (system a (nodes a y χ t) lam s).det ≠ 0 ∧
        rationalTest (matrix a (nodes a y χ t) lam s) := by
  filter_upwards [eventually_mem_nhdsWithin,no_charts ha hm hgen hr] with t hp h
  filter_upwards [normalExclusion a ha,h] with lam hl hh
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), nonconstantDet (matrix a (nodes a y χ t) lam s) := by
    by_contra hn
    obtain ⟨e,V,hg,hv⟩ := deformationLimit _ _ _ _ _ _ ha hr hp hl (not_eventually.mp hn)
    exact hh e hg ⟨V,hv⟩
  refine ⟨hl,?_⟩
  have hd := hr.valid (show 0 < t from hp)
  filter_upwards [hu,((nodeSystem _ _ _ _ ha hd hl.1).2.2.1.filter_mono nhdsWithin_le_nhds)]
    with s hs hs'
  exact ⟨hs', (polynomialMinors _ _ _ _ _ ha hd hl.1 hs').1,hs⟩

theorem nestedChoice : NestedChoice := by
  intro a M y χ ha hm hgen hr
  exact (nested_eventually ha hm hgen hr).frequently.mono fun _ ht =>
    ht.frequently.mono fun _ hl => ⟨hl.1,hl.2.frequently⟩

theorem nestedAbove : NestedAbove := by
  intro a M y χ ha hm hgen hr
  exact (nested_eventually ha hm hgen hr).frequently.mono fun _ ht =>
    (ht.filter_mono (nhdsGT_le_nhdsNE _)).frequently.mono fun _ hl => ⟨hl.1,hl.2.frequently⟩

theorem reflectedPair : ReflectedPair := by
  intro a p' ha he
  subst p'
  let y : Weights a := fun i => (i.val:ℝ)+1
  have hy : Function.Injective y := fun _ _ h =>
    Fin.val_injective (Nat.cast_injective (R := ℝ) (add_right_cancel h))
  have hp (i) : 0 < y i := by unfold y;positivity
  obtain ⟨M,hm,hgen⟩ := (generalFunctional a ha).2.2
  obtain ⟨χ,hr⟩ := exists_rule M hy hp
  obtain ⟨t,ht⟩ := (nestedChoice _ _ _ _ ha hm hgen hr).exists
  obtain ⟨lam,_,hl⟩ := ht.exists
  obtain ⟨s,_,hs⟩ := hl.exists
  exact ⟨matrix a (nodes a y χ t) lam s,hs⟩

end CriticalFeedback.Reflection
