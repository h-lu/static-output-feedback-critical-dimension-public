module

public import Solution.ResidueMoments

/-! # Definite sums obtained from the two nodal moments -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w b r : Fin (ell d) → ℝ}

theorem nodes.odd_coefficient (hw : nodes d w) (hd : d.valid) (ho : d.typeO)
    (i : Fin (ell d)) : ((d.L:ℝ)+1) * pVal d (w i) = w i+4 := by
  have h := (((nodeRule d hd (.inl ho)).2.2.2.2.2 _ hw).1 i).2.2.2.2.2
  rw [ite_eq_left ho.1] at h
  rw [h.2,mul_div_cancel₀ _ (by positivity)]

theorem nodes.mixed_coefficient (hw : nodes d w) (hd : d.valid) (hm : d.moving)
    (he : d.e = 0) (i : Fin (ell d)) : (d.L:ℝ) * pVal d (w i) = w i*(1+4*w i) := by
  have h := (((nodeRule d hd hm).2.2.2.2.2 _ hw).1 i).2.2.2.2.2
  rw [ite_eq_right (show d.e ≠ 1 by omega)] at h
  have hn : 0 < d.L := by have := hd.L_four;omega
  rw [h.2,mul_div_cancel₀ _ (by positivity)]

theorem negative_squares {k : ℕ} (c r : Fin k → ℝ) (h : ∀ i, c i < 0)
    (he : ∑ i, c i * (r i)^2 = 0) : r = 0 := by
  have ht := (sum_eq_zero_iff_of_nonpos
    (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i).le (sq_nonneg (r i)))).mp he
  exact funext fun i => sq_eq_zero_iff.mp ((mul_eq_zero.mp (ht i (mem_univ i))).resolve_left (h i).ne)

theorem signSums : SignSums := by
  intro d hd hm w b r hw h hx he
  obtain ⟨h₁,h₂⟩ := h
  have hn := hw.negative hd hm
  have hp := hw.p_pos hd hm
  refine ⟨?_,?_,?_⟩
  · intro ho
    have ht : ∑ i, (w i + 4)*w i*pVal d (w i)*(r i)^2 = 0 := by
      calc
        _ = (∑ i, w i*b i*r i) + 4*(∑ i, b i*r i) -
            (4*((d.L:ℝ)+1))*(∑ i, pVal d (w i)*r i) := by
          rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [he i,ite_eq_left ho.1]
          linear_combination 4 * r i * hw.odd_coefficient hd ho i
        _ = 0 := by rw [h₂,h₁,hx.1 (.inl ho)];ring
    exact ⟨ht,negative_squares _ _ (fun i => mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by linarith [hw.left hd hm ho.1 i]) (hn i)) (hp i)) ht⟩
  · intro h₀ hE
    have ht : ∑ i, (1+4*w i)*pVal d (w i)*(r i)^2 = 0 := by
      calc
        _ = (∑ i, b i*r i) + 4*(∑ i, w i*b i*r i) +
            (4*d.L:ℝ)*(∑ i, pVal d (w i)*r i) := by
          rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [he i,ite_eq_right (show d.e ≠ 1 by omega)]
          linear_combination -4 * r i * hw.mixed_coefficient hd hm h₀ i
        _ = 0 := by rw [h₂,h₁,hx.1 (.inr hE)];ring
    exact ⟨ht,negative_squares _ _ (fun i => mul_neg_of_neg_of_pos
      (by linarith [hw.right hd hm (show d.e ≠ 1 by omega) i]) (hp i)) ht⟩
  intro h₀ hO
  have hl : (d.L:ℝ) ≠ 0 := by exact_mod_cast (show d.L ≠ 0 by have := hd.L_four;omega)
  have ht : ∑ i, (b i)^2 / w i = 0 := by
    apply mul_left_cancel₀ hl
    calc
      _ = (∑ i, b i*r i) + 4*(∑ i, w i*b i*r i) - (4*d.L:ℝ)*(∑ i, b i) := by
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        have hb := he i
        rw [ite_eq_right (show d.e ≠ 1 by omega)] at hb
        rw [← mul_div_assoc,div_eq_iff (hn i).ne]
        linear_combination (d.L:ℝ) * b i * hb + b i * r i * hw.mixed_coefficient hd hm h₀ i
      _ = _ := by rw [h₁,h₂,hx.2 ⟨h₀,hO⟩];ring
  refine ⟨ht,negative_squares (fun i => (w i)⁻¹) b (fun i => inv_lt_zero.mpr (hn i)) ?_⟩
  simpa only [div_eq_inv_mul] using ht

end CriticalFeedback.Dilation.Move
