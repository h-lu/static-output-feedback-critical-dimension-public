module

public import Solution.SecondLimits

/-! # Uniform bounds near the reflection, before choosing any sequence -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move

theorem near_bound {ι : Type} (P : ℝ → ι → Prop) (f : ℝ → ι → ℝ)
    (h : ∀ (q : ℕ → ℝ) (x : ℕ → ι), Tendsto q atTop (𝓝 (-1)) → (∀ i, P (q i) (x i)) →
      ∃ (φ : ℕ → ℕ) (r : ℝ), StrictMono φ ∧ Tendsto (fun i => f (q (φ i)) (x (φ i))) atTop (𝓝 r)) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ q x, |q+1| < r → P q x → f q x ≤ C := by
  by_contra! hn
  choose q x hq hx hf using fun i : ℕ =>
    hn _ _ (Nat.cast_add_one_pos i) (one_div_pos.mpr (Nat.cast_add_one_pos i))
  have ht : Tendsto q atTop (𝓝 (-1)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_neg_eq_add]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun i => (hq i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,r,hφ,hr⟩ := h q x ht hx
  obtain ⟨B,hB⟩ := hr.bddAbove_range
  obtain ⟨i,hi⟩ := exists_nat_gt B
  have hb : (i:ℝ) ≤ φ i := by exact_mod_cast hφ.id_le i
  exact (hi.trans_le hb).not_ge ((le_add_of_nonneg_right zero_le_one).trans
    ((hf _).le.trans (hB (Set.mem_range_self i))))

variable {d : Size} {γ : ℝ}

@[expose] def form_size (d : Size) (q : ℝ) (a : FirstData (layout d)) :=
  normM a.MJ + normM a.MW +
    (normM (scaleM (C (δ q)⁻¹) (mpart 1 a.MJ)) +
      normM (scaleM (C (δ q)⁻¹) (mpart (1-lam d) a.MW)))

theorem form_bound (hd : d.valid) (hm : d.moving) (γ : ℝ) :
    ∃ C₀ r : ℝ, 0 < C₀ ∧ 0 < r ∧ ∀ q u a, |q+1| < r → first d γ q u a → form_size d q a ≤ C₀ := by
  let P (q : ℝ) (x : Bool × FirstData (layout d)) := first d γ q x.1 x.2
  have h : ∃ C₀ r : ℝ, 0 < C₀ ∧ 0 < r ∧ ∀ q x, |q+1| < r → P q x → form_size d q x.2 ≤ C₀ := by
    apply near_bound P (fun q x => form_size d q x.2)
    intro q x hq hx
    have ha : ∀ i, first d γ (q i) (x i).1 (x i).2 := hx
    obtain ⟨φ,U,hφ,hU⟩ := isometry_compact (fun i => (ha i).grades.1) (fun i => (ha i).isometry)
    obtain ⟨ψ,A,B,D,H,hψ,hA,hB,hD,hH⟩ := forms_compact hd hm
      (hq.comp hφ.tendsto_atTop) (fun i => ha (φ i)) hU
    exact ⟨_,_,hφ.comp hψ,(hA.norm.add hB.norm).add (hD.norm.add hH.norm)⟩
  obtain ⟨B,r,hB,hr,h⟩ := h
  exact ⟨B,r,hB,hr,fun q u a => h q (u,a)⟩

theorem scalar_bound (hd : d.valid) (hm : d.moving) (γ : ℝ) :
    ∃ C₀ r : ℝ, 0 < C₀ ∧ 0 < r ∧ ∀ q a, |q+1| < r → first d γ q true a →
      |a.v.α| + |a.v.β| ≤ C₀ := by
  apply near_bound (fun q a => first d γ q true a) (fun _ a => |a.v.α| + |a.v.β|)
  intro q a hq ha
  obtain ⟨φ,v,hφ,hv⟩ := moving_values_compact hd hm hq ha
  exact ⟨φ,_,hφ,hv.2.2.1.abs.add hv.2.2.2.abs⟩

theorem smallParts : SmallParts := by
  intro d hd hm γ
  obtain ⟨B,r,hb,hr,h⟩ := form_bound hd hm γ
  obtain ⟨D,t,hD,ht,g⟩ := scalar_bound hd hm γ
  refine ⟨max B D,min r t,hb.trans_le (le_max_left _ _),lt_min hr ht,?_⟩
  intro q u a hq ha
  have hf := (h q u a (lt_min_iff.mp hq).1 ha).trans (le_max_left B D)
  unfold form_size at hf
  refine ⟨(le_add_of_nonneg_right (add_nonneg (normM_nonneg _) (normM_nonneg _))).trans hf,?_,?_⟩
  · have he := (le_add_of_nonneg_left (add_nonneg (normM_nonneg _) (normM_nonneg _))).trans hf
    rw [normM_scale,normM_scale,abs_inv,← mul_add,inv_mul_le_iff₀ (abs_pos.mpr ha.valid.delta),
      mul_comm |δ q|] at he
    exact he
  rintro rfl
  exact (g q a (lt_min_iff.mp hq).2 ha).trans (le_max_right _ _)

end CriticalFeedback.Dilation.Move
