module

public import Solution.OuterExclusion

/-! # The exact small-root count and one bound for the full disc -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem recovered.root_bound (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hm : Positive a M) (hr : Rule a M y χ) (hl : l.ok a e) (hrig : l.rigid a e) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ i in atTop, ∀ z : ℂ,
      atC ((v i).core.barD e a (-1)) z = 0 → ‖z‖ < δ → ‖z‖ ≤ B * ρ i := by
  by_contra hn
  have ht (n : ℕ) : ∃ i : ℕ, ∃ z : ℂ, n ≤ i ∧ 0 < ρ i ∧
      atC ((v i).core.barD e a (-1)) z = 0 ∧ ‖z‖ < 1/((n:ℝ)+1) ∧ (n+1:ℝ)*ρ i < ‖z‖ := by
    have hh : ¬∀ᶠ i in atTop, ∀ z : ℂ, atC ((v i).core.barD e a (-1)) z = 0 →
        ‖z‖ < 1/((n:ℝ)+1) → ‖z‖ ≤ (n+1:ℝ)*ρ i :=
      fun he => hn ⟨_,_,by positivity,by positivity,he⟩
    obtain ⟨i,hi,hi',hp⟩ :=
      ((not_eventually.mp hh).and_eventually ((eventually_ge_atTop n).and h.2.1)).exists
    push Not at hi
    obtain ⟨z,hz,hz',hf⟩ := hi
    exact ⟨i,z,hi',hp.1,hz,hz',hf⟩
  choose φ z hφ hp hh hz hf using ht
  have hv : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hpos (n : ℕ) : 0 < ‖z n‖ :=
    (mul_pos (by positivity : 0 < (n+1:ℝ)) (hp n)).trans (hf n)
  apply (h.along hv).no_outer (z := z) ha hg hm hr hl hrig
    (Eventually.of_forall fun i => ⟨norm_pos_iff.mp (hpos i),hh i⟩)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    rw [Function.comp_apply,norm_div,Complex.norm_real,Real.norm_of_nonneg (hp i).le,
      div_le_div_iff₀ (hpos i) (by positivity),one_mul,mul_comm]
    exact (hf i).le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hz i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem smallRoots : SmallRoots := by
  intro a e M y χ ρ v l ha hg hm hr h hl hrig
  refine ⟨hl.multiplicity ha hg hrig,hl.W_coeff hrig,?_⟩
  obtain ⟨δ,B,hδ,hB,hb⟩ := h.root_bound ha hg hm hr hl hrig
  obtain ⟨R,hR,hr',hc⟩ := h.small_disc ha hg hl hrig hδ
  refine ⟨R,B,hR,hB,?_⟩
  filter_upwards [hb,hc] with i hi he
  exact ⟨he,fun z hz hn => hi z ((atC_map _ z).symm.trans hz) (hn.trans hr')⟩

end CriticalFeedback.Reflection
