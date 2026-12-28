module

public import Solution.RationalNormal

/-! # A compactness estimate uniform along the entire bad sequence -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (gradeV_nat normV normV_scale normV_compact normV_zero
  escape_real scaleV coeffNorm_scale)
variable {a J : ℕ}

theorem bigO_of_subsequences {f g : ℕ → ℝ}
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      IsBigO atTop (fun i => f (φ (ψ i))) (fun i => g (φ (ψ i)))) :
    IsBigO atTop f g := by
  by_contra hh
  have ht (n : ℕ) : ∃ i, n ≤ i ∧ (n:ℝ) * ‖g i‖ < ‖f i‖ := by
    by_contra! hn
    exact hh (IsBigO.of_bound n (eventually_atTop.mpr ⟨n,hn⟩))
  choose σ hσ hs using ht
  obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hσ tendsto_id)
  obtain ⟨ψ,hψ,hb⟩ := h _ hφ'
  obtain ⟨B,hB⟩ := isBigO_iff.mp hb
  have hu : Tendsto (fun i => (φ (ψ i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hφ.comp hψ).tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := (hB.and (hu.eventually (eventually_ge_atTop B))).exists
  exact (hs (φ (ψ i))).not_ge (hi.trans (mul_le_mul_of_nonneg_right hi' (norm_nonneg _)))

namespace BadSequence
variable (x : BadSequence a J)

theorem extract_scaled {t : ℕ → ℝ} {ρ B : ℝ} (hb : 0 < B)
    (ht : ∀ i, |t i| * x.τ i ≤ B) (hr : Tendsto (fun i => t i*x.s i) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ → ℕ) (U : RRow) (hφ : StrictMono φ), Scaled (x.subseq hφ) (t ∘ φ) ρ U := by
  let Y i := scaleV (C (t i)) (x.M i)
  obtain ⟨φ,P,hφ,hP⟩ := normV_compact (u := Y) hb
    (fun i => (gradeV_nat.mpr (x.M_grade i)).scale _)
    (fun i => (normV_scale _ _).le.trans (ht i))
  refine ⟨φ,fun j => embed (P j) / embed (nodeProduct x.D),hφ,hr.comp hφ.tendsto_atTop,
    fun j => ⟨node_ne x.D,fun i => Y (φ i) j,P j,fun i => ?_,?_,hP j⟩⟩
  · change embed (nodeProduct x.D) * (scalar (t (φ i)) * x.H (φ i) j) = embed (C _ * x.M (φ i) j)
    rw [mul_left_comm,x.M_eq,map_mul,scalar_eq]
  exact mul_div_cancel₀ _ (embed_ne_zero.mpr (node_ne x.D))

theorem tau_bound : ∃ B : ℝ, 0 < B ∧ ∀ i, x.τ i / x.s i ≤ B := by
  by_contra hh
  obtain ⟨φ,hφ,ht,hp⟩ := escape_real hh
  let y := x.subseq hφ
  let t i := (y.τ i)⁻¹
  have hy (i) : 0 < y.τ i := by
    have hh' := (lt_div_iff₀ (x.pos (φ i))).mp (hp i)
    rw [zero_mul] at hh';exact hh'
  have he (i) : |t i| * y.τ i = 1 := by
    rw [abs_of_pos (inv_pos.mpr (hy i)),inv_mul_cancel₀ (hy i).ne']
  have hz : Tendsto (fun i => t i*y.s i) atTop (𝓝 0) := by
    apply ht.inv_tendsto_atTop.congr'
    exact Eventually.of_forall fun i => by
      change (y.τ i/y.s i)⁻¹ = (y.τ i)⁻¹*y.s i
      rw [inv_div,div_eq_mul_inv,mul_comm]
  obtain ⟨ψ,U,hψ,hu⟩ := y.extract_scaled zero_lt_one (fun i => (he i).le) hz
  have hn : normV (cleared (nodeProduct (y.subseq hψ).D) ∘ U) = 1 :=
    tendsto_nhds_unique hu.tau (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (he (ψ i)).symm))
  have hne : U ≠ 0 := by
    intro h
    have hz' : cleared (nodeProduct (y.subseq hψ).D) ∘ U = 0 := by
      funext j
      rw [h,Function.comp_apply,Pi.zero_apply]
      exact cleared_eq (p := 0) (by rw [mul_zero,map_zero])
    rw [hz',normV_zero] at hn
    exact zero_ne_one hn
  obtain ⟨e,he'⟩ := (y.subseq hψ).leading
  exact hu.cannot_escape he' hne rfl

theorem tau_upper : IsBigO atTop x.τ x.s := by
  obtain ⟨B,_,hb⟩ := x.tau_bound
  refine IsBigO.of_bound B (Eventually.of_forall fun i => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ x.τ i from Dilation.normV_nonneg _),
    abs_of_pos (x.pos i)]
  exact (div_le_iff₀ (x.pos i)).mp (hb i)

theorem extract :
    ∃ (φ : ℕ → ℕ) (U : RRow) (hφ : StrictMono φ),
      Scaled (x.subseq hφ) (fun i => (x.s (φ i))⁻¹) 1 U := by
  obtain ⟨B,hb,ht⟩ := x.tau_bound
  have hg (i) : |(x.s i)⁻¹| * x.τ i ≤ B := by
    rw [abs_of_pos (inv_pos.mpr (x.pos i)),inv_mul_eq_div]
    exact ht i
  exact x.extract_scaled hb hg (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (inv_mul_cancel₀ (x.pos i).ne').symm))

end BadSequence
end CriticalFeedback.Reflection
