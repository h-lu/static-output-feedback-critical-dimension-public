module

public import Solution.OutsideSign

/-! # A strict bound on cancellation at −4 from the residue identities -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ}

theorem Family.residue_sum_zero (y : Family d) (hd : d.valid) (ho : equalOdd d) (hw : nodes d w) :
    ∑ i, residue d y.e (w i) = 0 := by
  have hm : d.moving := .inl ho.1
  have hn := ell_ge hd
  have hg := y.col.2.2.1
  rw [lam_eq hd hm,ho.1.1,Nat.cast_one] at hg
  have he : y.e.natDegree < ell d := by
    rcases hg with h | h
    · rw [h,natDegree_zero]
      omega
    omega
  exact (nodal_sum (node_degrees hd hm).1 (node_degrees hd hm).2.1 hw.1 hw.2 he).trans
    (hg.coeff_zero (by omega))

theorem strict_residue (hd : d.valid) (ho : equalOdd d) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ y : Family d,
      4*(y.e.eval (-4))^2 ≤ a * (y.b.eval (-4)*y.c.eval (-4)) := by
  have hm : d.moving := .inl ho.1
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  have hl := hw.left hd hm ho.1.1
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => -w i)
    ⟨⟨0,by have := ell_ge hd; omega⟩,mem_univ _⟩
  let M := -w k
  have hM : 0 < M := neg_pos.mpr (hw.negative hd hm k)
  refine ⟨M/4,by positivity,by dsimp only [M]; linarith [hl k],?_⟩
  intro y
  let u (p : RPoly) (i) := residue d p (w i)/(4+w i)
  have ht (i) : 0 < 4 + w i := by linarith [hl i]
  have hu (p : RPoly) (hp : grade ((ell d:ℤ)-1) p) :
      p.eval (-4) = -(E d).eval (-4) * ∑ i, u p i := by
    rw [hw.partial hd hm (fun i => (hl i).ne) hp,neg_mul,← mul_neg,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show -4-w i = -(4+w i) by ring,div_neg]
  have hr (i) := y.residues hd hm hw i
  simp only [ite_eq_left ho.1.1] at hr
  have hs : ∑ i, -w i * u y.e i = 4 * ∑ i, u y.e i := by
    calc
      _ = ∑ i, (4 * u y.e i - residue d y.e (w i)) := by
        apply sum_congr rfl
        intro i _
        unfold u
        field_simp [(ht i).ne']
        ring
      _ = _ := by rw [sum_sub_distrib,y.residue_sum_zero hd ho hw,sub_zero,mul_sum]
  have hb := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun i => M * u y.b i)
    (g := u y.c) (r := fun i => -w i * u y.e i)
    (fun i _ => mul_nonneg hM.le (div_nonneg (hr i).2.2.1 (ht i).le))
    (fun i _ => div_nonneg (hr i).2.2.2 (ht i).le) (by
      intro i _
      rw [mul_assoc]
      unfold u
      rw [div_mul_div_comm,(hr i).1,mul_pow,div_pow,sq (4+w i),← mul_div_assoc,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
      rw [sq (-w i),mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk i (mem_univ _))
        (mul_nonneg (neg_pos.mpr (hw.negative hd hm i)).le (sq_nonneg _)))
  rw [hs,← mul_sum] at hb
  have hc := y.col.2.1
  rw [lam_eq hd hm,ho.1.1,Nat.cast_one] at hc
  rw [hu _ (y.col.2.2.1.mono (by omega)),hu _ y.col.1,hu _ hc]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg ((E d).eval (-4)))]

end CriticalFeedback.Dilation.Move
