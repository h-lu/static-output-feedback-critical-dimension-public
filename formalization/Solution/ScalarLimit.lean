module

public import Solution.LimitDirection

/-! # Existence of the scalar obstruction with the prescribed finite poles -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Reflection
variable {a J : ℕ} {U : RRow} {e : Leading}

namespace BadSequence.AtScale
variable {x : BadSequence a J} (h : x.AtScale U)
include h

theorem scalar_data (he : represents a x.Z₀ e) :
    ∃ (w : RF) (β : ℝ), U = scaleR w (embed ∘ V x.lam e.P) ∧
      ScalarData a x.D x.lam e w (x.limitZ e U) β ∧
      Tendsto (fun i => x.c i / (x.s i)^2) atTop (𝓝 β) := by
  obtain ⟨w,hw⟩ := h.factor he
  obtain ⟨β,hβ,ht⟩ := h.c_equation he
  have hn := Scaled.nonzero h he one_ne_zero
  have hf := Scaled.decomposition h he
  have hm : w * stretch x.lam w * embed (W x.lam e.P) / scalar x.lam =
      scalar β * embed (e.Y a x.lam) - x.limitZ e U * embed (e.D a x.lam) := by
    have hp : embed (moveRow x.lam e.P 0) ≠ 0 :=
      embed_ne_zero.mpr (dil_ne x.hl.1.ne (triple_entry he.1.triple 0))
    apply mul_right_cancel₀ hp
    have hb := ht 0
    rw [← shifted_V x.hl.1.ne he.1.P_bound,← hw,hb,diff₀_eq he,sum₀_eq he,map_mul,map_mul]
    ring
  refine ⟨w,β,hw,?_,hβ⟩
  subst U
  refine ⟨hn,hm,fun j => ?_,rfl⟩
  obtain ⟨p,hp,hq⟩ := hf j
  simp only [one_mul] at hq
  exact ⟨p,hp,hq⟩

theorem H_over_s (j : Fin 3) : RFConverges (nodeProduct x.D) (J+2*d a)
    (fun i => x.H i j / scalar (x.s i)) (U j) := by
  have ht := Scaled.H h j
  simpa only [scalar,div_eq_mul_inv,map_inv₀,mul_comm] using ht

theorem Z_over_s (he : represents a x.Z₀ e) :
    RFConverges (bothProduct x.D x.lam) (2*J)
      (fun i => x.Z i / scalar ((x.s i)^2)) (x.limitZ e U) := by
  have ht := Scaled.Z_limit h he
  simpa only [scalar,div_eq_mul_inv,inv_pow,map_inv₀,map_one,one_mul,mul_comm] using ht

end BadSequence.AtScale

theorem scalarLimit : ScalarLimit := by
  intro a J D lam s c Y Y₀ ha hd hl hb hy
  let x : BadSequence a J := ⟨D,lam,s,c,Y,Y₀,ha,hd,hl,hb,hy⟩
  obtain ⟨h₁,h₂,h₃⟩ := x.estimates
  refine ⟨x.H₀_zero,x.τ_zero,h₁,x.tau_upper,h₂,h₃,?_⟩
  obtain ⟨φ,U,hφ,hu⟩ := x.extract
  have h : (x.subseq hφ).AtScale U := hu
  obtain ⟨e,he⟩ := x.leading
  obtain ⟨w,β,hw,hs,ht⟩ := h.scalar_data he
  refine ⟨e,φ,w,(x.subseq hφ).limitZ e U,β,he,hφ,hs,ht,?_,h.Z_over_s he⟩
  intro j
  have hh := h.H_over_s j
  rw [hw] at hh
  exact hh

end CriticalFeedback.Reflection
