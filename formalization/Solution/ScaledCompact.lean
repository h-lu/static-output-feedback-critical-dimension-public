module

public import Solution.FirstChartLimit

/-! # Simultaneous extraction for the normalized finite and reversed charts -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {B R : ℝ} {s : ℕ → Scaled}

@[expose] def Scaled.bounded (v : Scaled) (a : ℕ) (e : Grades) (B R : ℝ) : Prop :=
  v.core.ok e ∧ v.u.natDegree ≤ e.s₀+K₀ a ∧ coeffNorm v.u = 1 ∧
    v.π₀.natDegree ≤ e.s₀ ∧ coeffNorm v.π₀ ≤ B ∧ |v.β| ≤ B ∧ |v.inv| ≤ R

@[expose] def scaledConverges (a : ℕ) (e : Grades) (s : ℕ → Scaled) (z : Scaled) : Prop :=
  coreLimit e (fun i => (s i).core) z.core ∧
  PolyLimit (e.s₀+K₀ a) (fun i => (s i).u) z.u ∧
  PolyLimit e.s₀ (fun i => (s i).π₀) z.π₀ ∧
  Tendsto (fun i => (s i).β) atTop (𝓝 z.β) ∧ Tendsto (fun i => (s i).inv) atTop (𝓝 z.inv)

theorem compact_scaled_data (hB : 0 < B) (hs : ∀ i, (s i).bounded a e B R) :
    ∃ (φ : ℕ → ℕ) (z : Scaled), StrictMono φ ∧ scaledConverges a e (s ∘ φ) z := by
  obtain ⟨f,x,hf,hx⟩ := compact_core (x := fun i => (s i).core) (fun i => (hs i).1)
  obtain ⟨g,u,hg,hu,_⟩ := compact_norm_one (u := fun i => (s (f i)).u)
    (n := e.s₀+K₀ a) (fun _ => (hs _).2.1) (fun _ => (hs _).2.2.1)
  obtain ⟨r,p,hr,hp⟩ := compact_poly (fun i => (s (f (g i))).π₀)
    (d := e.s₀) (fun _ => grade_nat.mpr (hs _).2.2.2.1) hB (fun _ => (hs _).2.2.2.2.1)
  obtain ⟨q,b,hq,hb⟩ := compact_abs (x := fun i => (s (f (g (r i)))).β)
    (B := B) (fun _ => (hs _).2.2.2.2.2.1)
  obtain ⟨t,c,ht,hc⟩ := compact_abs (x := fun i => (s (f (g (r (q i))))).inv)
    (B := R) (fun _ => (hs _).2.2.2.2.2.2)
  exact ⟨_,⟨x,u,p,b,c⟩,hf.comp (hg.comp (hr.comp (hq.comp ht))),
    hx.along (hg.comp (hr.comp (hq.comp ht))).tendsto_atTop,
    hu.along (hr.comp (hq.comp ht)).tendsto_atTop,hp.along (hq.comp ht).tendsto_atTop,
    hb.comp ht.tendsto_atTop,hc⟩

theorem compact_scaled_tail (hB : 0 < B) (hs : ∀ᶠ i in atTop, (s i).bounded a e B R) :
    ∃ (φ : ℕ → ℕ) (z : Scaled), StrictMono φ ∧ scaledConverges a e (s ∘ φ) z := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hs
  let u := fun i : ℕ => m+i
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_left h m
  obtain ⟨φ,z,hφ,hz⟩ := compact_scaled_data (s := s ∘ u) (R := R) (a := a) (e := e)
    hB (fun i => hm (u i) (Nat.le_add_right _ _))
  exact ⟨_,z,hu.comp hφ,hz⟩

theorem normalized_bounded {y χ : Weights a} {v : Chart} {ρ lam : ℝ}
    (hv : v.ok a e y χ ρ lam) (hn : 0 < v.normN a e lam)
    (hp : coeffNorm v.π₀ ≤ B*v.normN a e lam) (hb : |v.β| ≤ B*v.normN a e lam^2)
    (hr : R ≤ B*v.normN a e lam) (hR : 0 < R) :
    (normalize a e lam v).bounded a e B (B/R) := by
  refine ⟨hv.1,normalize_degree hv,normalize_unit hn,
    (natDegree_C_mul_le _ _).trans hv.2.1,?_,?_,?_⟩
  · change coeffNorm (C (v.normN a e lam)⁻¹*v.π₀) ≤ _
    rw [coeffNorm_scale,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn,mul_comm];exact hp
  · change |v.β / v.normN a e lam^2| ≤ _
    rw [abs_div,abs_of_pos (pow_pos hn _),div_le_iff₀ (pow_pos hn _)];exact hb
  change |(v.normN a e lam)⁻¹| ≤ _
  rw [abs_of_pos (inv_pos.mpr hn),le_div_iff₀ hR,inv_mul_le_iff₀ hn,mul_comm];exact hr

end CriticalFeedback.Reflection
