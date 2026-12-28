module

public import Solution.NormalCompact

/-! # The two comparable scales and the two quadratic estimates -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection.BadSequence
open CriticalFeedback.Dilation (normV coeffNorm_scale)
variable {a J : ℕ} {x : BadSequence a J} {U : RRow} {e : Leading}

@[expose] def Zsize (x : BadSequence a J) (i : ℕ) :=
  coeffNorm (cleared (bothProduct x.D x.lam) (x.Z i))

@[expose] def AtScale (x : BadSequence a J) (U : RRow) :=
  Scaled x (fun i => (x.s i)⁻¹) 1 U

namespace AtScale
variable (h : x.AtScale U)
include h

theorem tau_lower : IsBigO atTop x.s x.τ := by
  obtain ⟨e,he⟩ := x.leading
  have hn := Scaled.tau_pos h (Scaled.nonzero h he one_ne_zero)
  have ht : Tendsto (x.τ / x.s) atTop
      (𝓝 (normV (cleared (nodeProduct x.D) ∘ U))) := by
    apply (Scaled.tau h).congr'
    refine Eventually.of_forall fun i => ?_
    simp only [abs_of_pos (inv_pos.mpr (x.pos i)),inv_mul_eq_div,Pi.div_apply]
  apply isBigO_of_div_tendsto_nhds _ _ (ht.inv₀ hn.ne' |>.congr' ?_)
  · filter_upwards [ht.eventually_ne hn.ne'] with i hi
    exact fun h => False.elim (hi (by rw [Pi.div_apply,h,zero_div]))
  exact Eventually.of_forall fun i => inv_div _ _

theorem c_equation (he : represents a x.Z₀ e) :
    ∃ β, Tendsto (fun i => x.c i / (x.s i)^2) atTop (𝓝 β) ∧
      ∀ j, shiftedNormal x.lam U j = scalar β*embed (x.diff₀ j) - x.limitZ e U*embed (x.sum₀ j) := by
  obtain ⟨β,hβ,hb⟩ := Scaled.quadratic h he
  simp only [show scalar 1 = 1 from map_one (algebraMap ℝ RF),one_mul] at hb
  exact ⟨β,hβ.congr' (Eventually.of_forall fun i => by simp only [inv_pow,inv_mul_eq_div]),hb⟩

theorem constant_bound : IsBigO atTop x.c (fun i => (x.τ i)^2) := by
  obtain ⟨e,he⟩ := x.leading
  obtain ⟨β,hβ,_⟩ := h.c_equation he
  exact (isBigO_of_div_tendsto_nhds (g := fun i => (x.s i)^2)
    (Eventually.of_forall fun i hi => False.elim (pow_ne_zero 2 (x.pos i).ne' hi))
    β hβ).trans (h.tau_lower.pow 2)

theorem correction_bound : IsBigO atTop x.Zsize (fun i => x.s i * x.τ i) := by
  obtain ⟨e,he⟩ := x.leading
  have ht := Converges.coeffNorm (Scaled.Z_limit h he).cleared_limit
  have hv : Tendsto (x.Zsize / (fun i => x.s i * x.s i)) atTop
      (𝓝 (coeffNorm (cleared (bothProduct x.D x.lam) (scalar 1 * x.limitZ e U)))) := by
    apply ht.congr'
    refine Eventually.of_forall fun i => ?_
    simp only [Pi.div_apply,Zsize,(x.Z_clear i).cleared_scale,coeffNorm_scale]
    rw [abs_of_nonneg (sq_nonneg _),inv_pow,inv_mul_eq_div,sq]
  exact (isBigO_of_div_tendsto_nhds
    (Eventually.of_forall fun i hi => False.elim ((mul_pos (x.pos i) (x.pos i)).ne' hi)) _ hv).trans
      ((isBigO_refl x.s atTop).mul h.tau_lower)

end AtScale

theorem estimates (x : BadSequence a J) :
    IsBigO atTop x.s x.τ ∧ IsBigO atTop x.c (fun i => (x.τ i)^2) ∧
      IsBigO atTop x.Zsize (fun i => x.s i*x.τ i) := by
  have he (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (U : RRow), ((x.subseq hφ).subseq hψ).AtScale U := by
    obtain ⟨ψ,U,hψ,h⟩ := (x.subseq hφ).extract
    exact ⟨ψ,hψ,U,h⟩
  refine ⟨bigO_of_subsequences fun φ hφ => ?_,bigO_of_subsequences fun φ hφ => ?_,
    bigO_of_subsequences fun φ hφ => ?_⟩
  · obtain ⟨ψ,hψ,_,h⟩ := he φ hφ
    exact ⟨ψ,hψ,h.tau_lower⟩
  · obtain ⟨ψ,hψ,_,h⟩ := he φ hφ
    exact ⟨ψ,hψ,h.constant_bound⟩
  obtain ⟨ψ,hψ,_,h⟩ := he φ hφ
  exact ⟨ψ,hψ,h.correction_bound⟩

end CriticalFeedback.Reflection.BadSequence
