module

public import Solution.TruncatedNorm

/-! # Uniform comparisons from sequential compactness of the core data -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {ι : Type} {e : Grades}

theorem interval_bound (f : ι → ℝ) (hpos : ∀ i, 0 < f i)
    (h : ∀ x : ℕ → ι, ∃ (φ : ℕ → ℕ) (r : ℝ), StrictMono φ ∧ 0 < r ∧
      Tendsto (fun i => f (x (φ i))) atTop (𝓝 r)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ i, c ≤ f i ∧ f i ≤ B := by
  obtain ⟨B,hB,hb⟩ := compact_bound f (fun x => by
    obtain ⟨φ,r,hφ,_,hr⟩ := h x
    exact ⟨φ,r,hφ,hr⟩)
  obtain ⟨D,hD,hd⟩ := compact_bound (fun i => (f i)⁻¹) (fun x => by
    obtain ⟨φ,r,hφ,hp,hr⟩ := h x
    exact ⟨φ,r⁻¹,hφ,hr.inv₀ hp.ne'⟩)
  exact ⟨D⁻¹,B,inv_pos.mpr hD,hB,fun i => ⟨(inv_le_comm₀ hD (hpos i)).mpr (hd i),hb i⟩⟩

theorem compact_abs {x : ℕ → ℝ} {B : ℝ} (h : ∀ i, |x i| ≤ B) :
    ∃ (φ : ℕ → ℕ) (r : ℝ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 r) := by
  obtain ⟨r,_,φ,hφ,hr⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
    (x := x) (fun i => abs_le.mp (h i))
  exact ⟨φ,r,hφ,hr⟩

structure CoreBox (e : Grades) where
  v : Core
  lam : ℝ
  core : v.ok e
  near : |lam+1| ≤ 1/2

namespace CoreBox

theorem ne (x : CoreBox e) : x.lam ≠ 0 := by
  have := le_trans (le_abs_self _) x.near
  linarith

theorem compact (x : ℕ → CoreBox e) :
    ∃ (φ : ℕ → ℕ) (z : CoreBox e), StrictMono φ ∧
      coreLimit e (fun i => (x (φ i)).v) z.v ∧
      Tendsto (fun i => (x (φ i)).lam) atTop (𝓝 z.lam) := by
  obtain ⟨ψ,c,hψ,hc⟩ := compact_core (x := fun i => (x i).v) (fun i => (x i).core)
  obtain ⟨θ,t,hθ,ht⟩ := compact_abs (x := fun i => (x (ψ i)).lam) (B := 2) (fun i => by
    have := abs_le.mp (x (ψ i)).near
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have hh : |t+1| ≤ 1/2 := le_of_tendsto (ht.add_const 1).abs
    (Eventually.of_forall fun i => (x _).near)
  have hv := hc.closed (Eventually.of_forall fun i => (x _).core)
  exact ⟨_,⟨c,t,hv,hh⟩,hψ.comp hθ,hc.along hθ.tendsto_atTop,ht⟩

@[expose] def ContinuousValue (f : CoreBox e → ℝ) : Prop :=
  ∀ (x : ℕ → CoreBox e) (z : CoreBox e),
    coreLimit e (fun i => (x i).v) z.v →
      Tendsto (fun i => (x i).lam) atTop (𝓝 z.lam) →
        Tendsto (fun i => f (x i)) atTop (𝓝 (f z))

theorem ContinuousValue.bounds {f : CoreBox e → ℝ} (h : ContinuousValue f) (hp : ∀ x, 0 < f x) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ i, c ≤ f i ∧ f i ≤ B := by
  apply interval_bound _ hp
  intro x
  obtain ⟨φ,z,hφ,hc,ht⟩ := compact x
  exact ⟨φ,f z,hφ,hp z,h (x ∘ φ) z hc ht⟩

theorem ContinuousValue.upper {f : CoreBox e → ℝ} (h : ContinuousValue f) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B := by
  apply compact_bound
  intro x
  obtain ⟨φ,z,hφ,hc,ht⟩ := compact x
  exact ⟨φ,f z,hφ,h (x ∘ φ) z hc ht⟩

end CoreBox
end CriticalFeedback.Reflection
