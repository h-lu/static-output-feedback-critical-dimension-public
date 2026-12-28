module

public import Solution.ComplexLimits

/-! # Local root counts with multiplicity under coefficient limits -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

@[expose] def discCount (R : ℝ) (p : CPoly) := (p.roots.filter (fun z => ‖z‖ < R)).card

variable {n : ℕ} {u : ℕ → CPoly} {p : CPoly} {z : ℂ} {R : ℝ}

theorem discCount_le (R : ℝ) (p : CPoly) : discCount R p ≤ p.natDegree :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_roots' p)

theorem discCount_zero (p : CPoly) (R : ℝ) :
    discCount R p = 0 ↔ ∀ t ∈ p.roots, R ≤ ‖t‖ := by
  simp only [discCount,Multiset.card_eq_zero,Multiset.filter_eq_nil,not_lt]

theorem outside_estimate (hd : p.natDegree ≤ n) (h : discCount R p = 0)
    (hz : ‖z‖ < R) (w : ℂ) :
    ‖p.eval w‖ ≤ (1 + ‖w-z‖/(R-‖z‖))^n * ‖p.eval z‖ := by
  let b := 1 + ‖w-z‖/(R-‖z‖)
  have hr := sub_pos.mpr hz
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have bound (s : Multiset ℂ) (hs : ∀ t ∈ s, R ≤ ‖t‖) :
      ‖(s.map (fun t => w-t)).prod‖ ≤ b^s.card * ‖(s.map (fun t => z-t)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons t s ih =>
      have ht : R ≤ ‖t‖ := hs t (by simp)
      have hl : R-‖z‖ ≤ ‖z-t‖ := by
        rw [norm_sub_rev]
        exact (sub_le_sub ht le_rfl).trans (norm_sub_norm_le t z)
      have hu : ‖w-t‖ ≤ b * ‖z-t‖ := by
        calc
          _ ≤ ‖w-z‖+‖z-t‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (w-z) (z-t)
          _ = ‖z-t‖+‖w-z‖/(R-‖z‖)*(R-‖z‖) := by rw [div_mul_cancel₀ _ hr.ne',add_comm]
          _ ≤ b * ‖z-t‖ := by
            unfold b
            rw [add_mul,one_mul]
            exact add_le_add_right (mul_le_mul_of_nonneg_left hl (by positivity)) _
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
        norm_mul,norm_mul,Multiset.card_cons,pow_succ]
      refine (mul_le_mul hu (ih fun r h' => hs r (Multiset.mem_cons_of_mem h'))
        (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).trans ?_
      exact le_of_eq (by ring)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots w,(IsAlgClosed.splits p).eval_eq_prod_roots z,
    norm_mul,norm_mul]
  have hp := bound p.roots ((discCount_zero p R).mp h)
  refine (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_comm ‖p.leadingCoeff‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hb ((card_roots' p).trans hd)) (norm_nonneg _)) (norm_nonneg _)

theorem CLimit.disc_nonempty (h : CLimit n u p) (hp : p ≠ 0)
    (he : discCount R p ≠ 0) : ∀ᶠ i in atTop, discCount R (u i) ≠ 0 := by
  rw [ne_eq,discCount_zero] at he
  push Not at he
  obtain ⟨z,hz,hz'⟩ := he
  have hzero : p.eval z = 0 := (mem_roots hp).mp hz
  obtain ⟨w,hw⟩ : ∃ w, p.eval w ≠ 0 := by
    by_contra! hf
    exact hp (Polynomial.funext fun w => (hf w).trans eval_zero.symm)
  have hez := ((h.eval (x := fun _ => z) tendsto_const_nhds).norm).const_mul
    ((1+‖w-z‖/(R-‖z‖))^n)
  rw [hzero,norm_zero,mul_zero] at hez
  filter_upwards [h.2.1,hez.eventually_lt (h.eval (x := fun _ => w) tendsto_const_nhds).norm
    (norm_pos_iff.mpr hw)] with i hi hi' hi0
  exact hi'.not_ge (outside_estimate hi hi0 hz' w)

theorem remove_factor (hz : p.eval z = 0) : (X-C z)*(-divided p z) = p := by
  rw [mul_neg,divided_mul,hz,map_zero,zero_sub,neg_neg]

theorem discCount_remove (hp : p ≠ 0) (hz : p.eval z = 0) (ht : ‖z‖ < R) :
    discCount R p = 1 + discCount R (-divided p z) := by
  have he := remove_factor hz
  have hn : (X-C z)*(-divided p z) ≠ 0 := by rw [he]; exact hp
  have hr := roots_mul hn
  rw [he,roots_X_sub_C] at hr
  simp only [discCount,hr,Multiset.filter_add,Multiset.card_add,Multiset.filter_singleton,
    ite_eq_left ht,Multiset.card_singleton]

theorem CLimit.disc_stable (h : CLimit n u p) (hp : p ≠ 0)
    (hb : ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≠ R) :
    ∀ᶠ i in atTop, discCount R (u i) = discCount R p := by
  induction n generalizing u p with
  | zero =>
    filter_upwards [h.2.1] with i hi
    exact (Nat.eq_zero_of_le_zero ((discCount_le _ _).trans hi)).trans
      (Nat.eq_zero_of_le_zero ((discCount_le _ _).trans h.1)).symm
  | succ n ih =>
    by_contra hf
    have he : ∃ᶠ i in atTop, discCount R (u i) ≠ discCount R p ∧
        u i ≠ 0 ∧ discCount R (u i) ≠ 0 := by
      have hw : ∃ᶠ i in atTop, discCount R (u i) ≠ discCount R p := not_eventually.mp hf
      by_cases ht : discCount R p = 0
      · exact (hw.and_eventually (h.nonzero hp)).mono fun _ h' => ⟨h'.1,h'.2,ht ▸ h'.1⟩
      exact hw.and_eventually ((h.nonzero hp).and (h.disc_nonempty hp ht))
    obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop he
    have hr (i : ℕ) : ∃ z : ℂ, (u (φ i)).eval z = 0 ∧ ‖z‖ < R := by
      have ht := (hφ' i).2.2
      rw [ne_eq,discCount_zero] at ht
      push Not at ht
      obtain ⟨z,hz,hz'⟩ := ht
      exact ⟨z,(mem_roots (hφ' i).2.1).mp hz,hz'⟩
    choose x hx hx' using hr
    obtain ⟨z,hz,ψ,hψ,hxlim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
      (x := x) (fun i => by rw [Metric.mem_closedBall,dist_zero_right]; exact (hx' i).le)
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    have hu := (h.along hφ.tendsto_atTop).along hψ.tendsto_atTop
    have hz0 : p.eval z = 0 := tendsto_nhds_unique_of_eventuallyEq (hu.eval hxlim)
      tendsto_const_nhds (Eventually.of_forall fun i => hx (ψ i))
    have hzr := hz.lt_of_ne (hb z hz0)
    have hrz := remove_factor hz0
    have ht : -divided p z ≠ 0 := fun hh => hp (by rw [← hrz,hh,mul_zero])
    have ht' : ∀ t : ℂ, (-divided p z).eval t = 0 → ‖t‖ ≠ R := by
      intro t hh
      exact hb t (by rw [← hrz,eval_mul,hh,mul_zero])
    obtain ⟨i,hi⟩ := (ih (hu.remove hxlim) ht ht').exists
    apply (hφ' (ψ i)).1
    rw [discCount_remove (hφ' (ψ i)).2.1 (hx _) (hx' _),discCount_remove hp hz0 hzr]
    exact congrArg (1+·) hi

theorem CLimit.small (h : CLimit n u p) (hp : p ≠ 0) {B : ℝ} (hb : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ R < B ∧ ∀ᶠ i in atTop, discCount R (u i) = p.rootMultiplicity 0 := by
  have hq : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ z ∈ p.roots.toFinset, z ≠ 0 → R < ‖z‖ := by
    rw [eventually_all_finset]
    intro z _
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ he => (he hz).elim
    exact ((eventually_lt_nhds (norm_pos_iff.mpr hz)).filter_mono nhdsWithin_le_nhds).mono
      fun _ hi _ => hi
  obtain ⟨R,hr,hR,hR'⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and
    (((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds).and hq)).exists
  change 0 < R at hr
  have ht (z : ℂ) (hz : z ∈ p.roots) : z = 0 ∨ R < ‖z‖ :=
    or_iff_not_imp_left.mpr (hR' z (Multiset.mem_toFinset.mpr hz))
  have hx : discCount R p = p.rootMultiplicity 0 := by
    rw [discCount,← count_roots,Multiset.count_eq_card_filter_eq]
    congr 1
    apply Multiset.filter_congr
    intro z hz
    rcases ht z hz with rfl|hl
    · simp [hr]
    exact iff_of_false hl.not_gt (fun he => by rw [← he,norm_zero] at hl; exact hr.not_gt hl)
  refine ⟨R,hr,hR,?_⟩
  rw [← hx]
  apply h.disc_stable hp
  intro z hz
  rcases ht z ((mem_roots hp).mpr hz) with rfl|hl
  · rw [norm_zero];exact hr.ne
  exact hl.ne'

theorem CLimit.large (h : CLimit n u p) (hp : p ≠ 0) (B : ℝ) :
    ∃ R : ℝ, B < R ∧ ∀ᶠ i in atTop, discCount R (u i) = discCount R p := by
  have hq : ∀ᶠ R in atTop, ∀ z ∈ p.roots.toFinset, ‖z‖ < R :=
    (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop B).and hq).exists
  exact ⟨R,hr,h.disc_stable hp fun z hz => (hR z (Multiset.mem_toFinset.mpr
    ((mem_roots hp).mpr hz))).ne⟩

end CriticalFeedback.Reflection
