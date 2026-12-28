module

public import Solution.HigherVanish

/-! # The iterated limiting polynomial equation at the finite points -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Scaled}

theorem iterated_extract (ha : 1 ≤ a) (hg : e.ok a)
    (hv : ∀ i, 0 < ρ i ∧ fromFirst a e y χ (ρ i) (v i)) :
    ∃ (φ : ℕ → ℕ) (x : Core) (u : RPoly) (b : ℝ), StrictMono φ ∧
      coreLimit e (fun i => (v (φ i)).core) x ∧
      PolyLimit (e.s₀+K₀ a) (fun i => (v (φ i)).u) u ∧
      Tendsto (fun i => (v (φ i)).β) atTop (𝓝 b) := by
  obtain ⟨B,_,hb⟩ := uniform_beta ha hg
  have h (i) : |(v i).β| ≤ B := hb ⟨⟨_,(-1:ℝ),(hv i).2.core,by norm_num⟩,_,_,
    (hv i).2.u_bound,(hv i).2.unit,(hv i).2.div ha hg⟩
  obtain ⟨φ,x,hφ,hx⟩ := compact_core (x := fun i => (v i).core) (fun i => (hv i).2.core)
  obtain ⟨ψ,u,hψ,hu,_⟩ := compact_norm_one (u := fun i => (v (φ i)).u)
    (fun i => (hv (φ i)).2.u_bound) (fun i => (hv (φ i)).2.unit)
  obtain ⟨θ,b,hθ,ht⟩ := compact_abs (x := fun i => (v (φ (ψ i))).β)
    (B := B) (fun _ => h _)
  exact ⟨_,x,u,b,hφ.comp (hψ.comp hθ),hx.along (hψ.comp hθ).tendsto_atTop,hu.along hθ.tendsto_atTop,ht⟩

theorem finiteLimit : FiniteLimit := by
  intro a e M y χ ha hg hm hr ρ v ht hv
  have hh := higher_vanish ha hg hm hr ht hv
  refine ⟨hh,?_⟩
  obtain ⟨φ,x,u,b,hφ,hx,hu,hb⟩ := iterated_extract ha hg hv
  have hc : ∀ᶠ i in atTop, (v (φ i)).core.ok e :=
    Eventually.of_forall fun i => (hv (φ i)).2.core
  have hd := scaled_limit ha hg (by norm_num : (-1:ℝ) ≠ 0) tendsto_const_nhds hc hx hu hb
    (Eventually.of_forall fun i => (hv (φ i)).2.div ha hg)
  unfold scaledDiv at hd
  rw [factorβ_neg,neg_one_mul,show dilate (-1) u = negArg u by simp [dilate,negArg]] at hd
  obtain ⟨η,hη⟩ := hd
  have hn := unit_poly_limit hu (Eventually.of_forall fun i => (hv (φ i)).2.unit)
  have hdeg : u.natDegree ≤ e.R := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have hR := (indexArithmetic a e ha hg).2.1
    have h := (hh (k-e.s₀) (by omega)).comp hφ.tendsto_atTop
    rw [Nat.add_sub_of_le (by omega : e.s₀ ≤ k)] at h
    exact tendsto_nhds_unique (hu.coeffs k) h
  refine ⟨φ,⟨x,u,-b,η⟩,hφ,ht.comp hφ.tendsto_atTop,fun i => hv (φ i),hx,hu,?_,
    ⟨hx.closed hc,hn,hdeg,?_⟩⟩
  · simpa only [Function.comp_apply,neg_neg] using hb
  change u * negArg u * x.w = C (-b)*x.Y a (-1) + η*x.D a (-1)
  rw [mul_comm η,← hη,add_sub_cancel]

end CriticalFeedback.Reflection
