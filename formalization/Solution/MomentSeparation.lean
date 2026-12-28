module

public import Solution.UniformCore

/-! # A test of bounded degree separating the normalized products -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {e : Grades} {a k n : ℕ} {M : Moments ℝ a} {f g p q : RPoly}

theorem mom_zero_product (hq : q.natDegree ≤ k)
    (h : ∀ i ≤ k, applyMom a M (X^i*p) = 0) : applyMom a M (q*p) = 0 := by
  change momMap a M (q*p) = 0
  rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq),sum_mul,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [mul_assoc]
  exact (mom_scale _ _ _ _).trans (by rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_zero])

theorem moment_test (ha : 1 ≤ a) (hm : Positive a M) (hg : e.ok a)
    (hf : f.natDegree ≤ e.g) (hd : g.natDegree ≤ e.M a) (hn : f ≠ 0) (hn' : g ≠ 0) :
    ∃ i ≤ e.g, applyMom a M (X^i*(f*g*dilate (-1) g)) ≠ 0 := by
  by_contra! ht
  have he := mom_zero_product ((negArg_degree f).le.trans hf) ht
  rw [show dilate (-1) g = negArg g by simp [dilate,negArg],
    show negArg f * (f*g*negArg g) = f*g * negArg (f*g) by rw [negArg_mul];ring] at he
  exact (hm _ (natDegree_mul_le.trans ((Nat.add_le_add hf hd).trans (hg.mom ha).le))
    (mul_ne_zero hn hn')).ne' he

theorem compact_norm_one {u : ℕ → RPoly} (hu : ∀ i, (u i).natDegree ≤ n)
    (hn : ∀ i, coeffNorm (u i) = 1) :
    ∃ (φ : ℕ → ℕ) (p : RPoly), StrictMono φ ∧ PolyLimit n (u ∘ φ) p ∧ coeffNorm p = 1 := by
  obtain ⟨φ,p,hφ,hp⟩ := compact_poly u (fun i => grade_nat.mpr (hu i)) zero_lt_one (fun i => (hn i).le)
  exact ⟨φ,p,hφ,hp,unit_poly_limit hp (Eventually.of_forall fun _ => hn _)⟩

theorem of_norm_one (hp : coeffNorm p = 1) : p ≠ 0 :=
  fun h => zero_ne_one (by rw [← hp,h,coeffNorm_zero])

theorem near_neg_one {l b : ℕ → ℝ} (ht : Tendsto b atTop (𝓝 0))
    (hl : ∀ i, |l i+1| ≤ b i) : Tendsto l atTop (𝓝 (-1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [Real.dist_eq,sub_neg_eq_add];exact hl i) ht

theorem momentSeparation : MomentSeparation := by
  intro a M e ha hm hg
  by_contra! h
  let b := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hb (i : ℕ) : 0 < b i := by unfold b;positivity
  have ht : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose l hl f g hf hd hn hn' hs using fun i => h _ _ (hb i) (hb i)
  have hl' := near_neg_one ht (fun i => (hl i).le)
  obtain ⟨φ,F,hφ,hF,hfn⟩ := compact_norm_one hf hn
  obtain ⟨ψ,G,hψ,hG,hgn⟩ := compact_norm_one (u := g ∘ φ) (fun i => hd _) (fun i => hn' _)
  have hh := (hφ.comp hψ).tendsto_atTop
  obtain ⟨i,hi,he⟩ := moment_test ha hm hg hF.1 hG.1 (of_norm_one hfn) (of_norm_one hgn)
  have hu := (hF.coeffs.along hψ.tendsto_atTop).mul hG.coeffs
  have hv := hu.mul (dilate_limit (hl'.comp hh) hG.coeffs)
  have hw := moment_limit (tendsto_const_nhds (x := M)) ((CoeffTendsto.const _ (X^i)).mul hv)
  exact (abs_pos.mpr he).not_ge (le_of_tendsto_of_tendsto' hw.abs (ht.comp hh)
    (fun j => (hs (φ (ψ j)) i hi).le))

end CriticalFeedback.Reflection
