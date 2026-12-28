module

public import Solution.BackwardIdentity

/-! # Passing a moving two-term relation to the limit -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback

variable {n m : ℕ} {u v : ℕ → RPoly} {f g : RPoly}

theorem Converges.diff_norm (h : Converges atTop n u f) :
    Tendsto (fun i => CriticalFeedback.coeffNorm (u i-f)) atTop (𝓝 0) := by
  have he : PolyLimit n (fun i => u i-f) (f-f) :=
    (h.coeffs.sub (CoeffTendsto.const _ _)).in_grade (h.2.1.mono fun i hi =>
      natDegree_sub_le _ _ |>.trans (max_le hi h.1))
  simpa using Converges.coeffNorm he

theorem Converges.prod (h : Converges atTop n u f) (k : Converges atTop m v g) :
    PolyLimit (n+m) (fun i => u i*v i) (f*g) :=
  (h.coeffs.mul k.coeffs).in_grade ((h.2.1.and k.2.1).mono fun _ hi =>
    natDegree_mul_le.trans (Nat.add_le_add hi.1 hi.2))

namespace Dilation
variable {a b t : ℕ} {J W T : RPoly} {j w D H F : ℕ → RPoly}

theorem separate_bounds (hj : PolyLimit n j J) (hw : PolyLimit m w W)
    (hJ : J ≠ 0) (hW : W ≠ 0) (hc : IsCoprime J W)
    (ha : a < W.natDegree ∨ b < J.natDegree)
    (hd : ∀ i, grade a (D i)) (hh : ∀ i, grade b (H i))
    (hT : PolyLimit t F T) (he : ∀ i, F i = j i * D i + w i * H i) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, coeffNorm (D i) ≤ B ∧ coeffNorm (H i) ≤ B := by
  obtain ⟨r,c,hr,hc',h⟩ := uniformSeparation J W a b hJ hW hc ha
  obtain ⟨M,hM⟩ := (Converges.coeffNorm hT).bddAbove_range
  refine ⟨max 1 (c*M),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hj.diff_norm.eventually (gt_mem_nhds hr),
    hw.diff_norm.eventually (gt_mem_nhds hr)] with i hi hi'
  have hb := h (j i) (w i) _ _ hi hi' (hd i) (hh i)
  rw [← he] at hb
  have hx := hb.trans ((mul_le_mul_of_nonneg_left (hM (Set.mem_range_self i)) hc'.le).trans
    (le_max_right 1 _))
  exact ⟨(le_add_of_nonneg_right (coeffNorm_nonneg (H i))).trans hx,
    (le_add_of_nonneg_left (coeffNorm_nonneg (D i))).trans hx⟩

theorem separate_limits (hj : PolyLimit n j J) (hw : PolyLimit m w W)
    (hJ : J ≠ 0) (hW : W ≠ 0) (hc : IsCoprime J W)
    (ha : a < W.natDegree ∨ b < J.natDegree)
    (hd : ∀ i, grade a (D i)) (hh : ∀ i, grade b (H i))
    (hT : PolyLimit t F T) (he : ∀ i, F i = j i * D i + w i * H i) :
    ∃ (φ : ℕ → ℕ) (A B : RPoly), StrictMono φ ∧
      PolyLimit a (fun i => D (φ i)) A ∧ PolyLimit b (fun i => H (φ i)) B ∧ T = J*A + W*B := by
  obtain ⟨B,hb,h⟩ := separate_bounds hj hw hJ hW hc ha hd hh hT he
  obtain ⟨ψ,hψ,hb'⟩ := eventually_strict h
  obtain ⟨ρ,A,hρ,hA⟩ := compact_poly (D ∘ ψ) (fun _ => hd _) hb (fun i => (hb' i).1)
  obtain ⟨μ,B',hμ,hB⟩ := compact_poly (H ∘ ψ ∘ ρ) (fun _ => hh _) hb
    (fun i => (hb' _).2)
  have hφ := hψ.comp (hρ.comp hμ)
  have hu := hA.along hμ.tendsto_atTop
  have ht := hφ.tendsto_atTop
  refine ⟨_,A,B',hφ,hu,hB,?_⟩
  exact (hT.coeffs.along ht).unique (((hj.coeffs.along ht).mul hu.coeffs).add
    ((hw.coeffs.along ht).mul hB.coeffs)) (Eventually.of_forall fun _ => he _)

theorem relation_limit (hj : PolyLimit n j J) (hw : PolyLimit m w W)
    (hJ : J ≠ 0) (hW : W ≠ 0) (hc : IsCoprime J W)
    (ha : a < W.natDegree ∨ b < J.natDegree)
    (hT : CoeffTendsto atTop F T)
    (he : ∀ i, ∃ D H : RPoly, grade a D ∧ grade b H ∧ F i = j i * D + w i * H) :
    ∃ A B : RPoly, grade a A ∧ grade b B ∧ T = J*A + W*B := by
  choose D H hd hh he' using he
  have hg : PolyLimit (max (n+a) (m+b)) F T := by
    apply hT.in_grade
    filter_upwards [hj.2.1,hw.2.1] with i hi h
    rw [he']
    exact (natDegree_add_le _ _).trans (max_le_max
      (natDegree_mul_le.trans (Nat.add_le_add hi (grade_nat.mp (hd i))))
      (natDegree_mul_le.trans (Nat.add_le_add h (grade_nat.mp (hh i)))))
  obtain ⟨_,A,B,_,hA,hB,heq⟩ := separate_limits hj hw hJ hW hc ha hd hh hg he'
  exact ⟨A,B,grade_nat.mpr hA.1,grade_nat.mpr hB.1,heq⟩

end Dilation
end CriticalFeedback
