module

public import Solution.StackShift

/-! # Positivity and normalization of the full exterior vector -/

public section
noncomputable section
open Finset Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

variable {N m d : ℕ} {w : Blade N m}

theorem coeffNorm_sq {f : RPoly} (hf : f.natDegree ≤ d) :
    coeffNorm f ^ 2 = coeffDot d f f := by
  unfold coeffNorm coeffDot
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [sq]
  apply sum_subset (range_mono (Nat.succ_le_succ hf))
  intro i _ hi
  rw [mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem coeffNorm_pos {f : RPoly} (h : f ≠ 0) : 0 < coeffNorm f := by
  have he := coeffDot_pos le_rfl h
  rw [← coeffNorm_sq le_rfl] at he
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => by
    rw [show coeffNorm f = 0 from e.symm] at he
    simp at he

theorem mass_pos {r} (hr : w r ≠ 0) : 0 < mass w :=
  Real.sqrt_pos.mpr (sum_pos' (fun _ _ => sq_nonneg _)
    ⟨r,mem_univ _,sq_pos_of_pos (coeffNorm_pos hr)⟩)

theorem mass_ne (h : mass w ≠ 0) : ∃ r, w r ≠ 0 := by
  by_contra! he
  simp [mass,he,coeffNorm] at h

theorem mass_sq (hd : ∀ r, (w r).natDegree ≤ d) :
    mass w ^ 2 = ∑ r, coeffDot d (w r) (w r) := by
  rw [mass,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_congr rfl fun r _ => coeffNorm_sq (hd r)

theorem scaled_mass (hd : ∀ r, (w r).natDegree ≤ d) (h : mass w ≠ 0) :
    (∑ r, coeffDot d (scaledBlade w r) (scaledBlade w r)) = 1 := by
  simp only [scaledBlade,coeffDot_scale,← mul_sum,← mass_sq hd,inv_pow,inv_mul_cancel₀
    (pow_ne_zero 2 h)]

theorem blade_compact (u : ℕ → Blade N m) (hd : ∀ n r, (u n r).natDegree ≤ d)
    (h : ∀ n, mass (u n) ≠ 0) :
    ∃ (ψ : ℕ → ℕ) (w : Blade N m), StrictMono ψ ∧
      bladeLim d (fun i => scaledBlade (u (ψ i))) w ∧ mass w = 1 := by
  let v n := scaledBlade (u n)
  have hs (n) : (∑ r, coeffDot d (v n r) (v n r)) = 1 := scaled_mass (hd n) (h n)
  obtain ⟨ψ,w,hψ,hw⟩ := compact_coefficients (fun _ => d) v
    (fun n r => (natDegree_C_mul_le _ _).trans (hd n r))
    (fun n r => (single_le_sum (f := fun r => coeffDot d (v n r) (v n r))
      (fun r _ => coeffDot_nonneg _ _) (mem_univ r)).trans (hs n).le)
  refine ⟨ψ,w,hψ,hw,?_⟩
  have he : (∑ r, coeffDot d (w r) (w r)) = 1 := tendsto_nhds_unique
    (tendsto_finsetSum _ (fun r _ => (hw r).coeffs.dot (hw r).coeffs d))
    (by simp only [hs];exact tendsto_const_nhds)
  rw [← mass_sq (fun r => (hw r).1)] at he
  nlinarith [show 0 ≤ mass w from Real.sqrt_nonneg _]

theorem stackRank : StackRank := by
  intro d hd q c ε H hq hε hh
  obtain ⟨r,hr⟩ := blade_ne_of_eval (eval_frame hd hq hε.ne' c H hh)
  refine ⟨frame_of_blade hr,mass_pos hr,stack_shift hq.1.ne c ε ?_⟩
  have he := (dimensions d hd).2.1
  intro b j
  cases b
  · exact lt_of_le_of_lt (gradeV_nat.mp hh.2.1 j) (by omega)
  · exact lt_of_le_of_lt (gradeV_nat.mp hh.1 j) (by omega)

end CriticalFeedback.Dilation
