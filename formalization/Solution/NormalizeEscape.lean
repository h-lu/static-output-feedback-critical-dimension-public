module

public import Solution.SeparationLimit

/-! # Unit limits extracted from unbounded coefficients -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n d : ℕ} {u : ℕ → RPoly}

theorem escape_real {f : ℕ → ℝ} (h : ¬∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => f (φ i)) atTop atTop ∧ ∀ i, 0 < f (φ i) := by
  push Not at h
  have he (k : ℕ) : ∃ i, k ≤ i ∧ k+1 < f i := by
    obtain ⟨M,hM⟩ := ((Set.finite_Iic k).image f).bddAbove
    obtain ⟨i,hi⟩ := h (max (k+1) M) (lt_of_lt_of_le (Nat.cast_add_one_pos k) (le_max_left _ _))
    exact ⟨i,by
      by_contra! h'
      exact hi.not_ge ((hM (Set.mem_image_of_mem f (Set.mem_Iic.mpr h'.le))).trans (le_max_right _ _)),
      (le_max_left _ _).trans_lt hi⟩
  choose ψ hψ hψ' using he
  obtain ⟨ρ,hρ,hr⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hψ tendsto_id)
  have ht : Tendsto (fun i => f (ψ i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (hψ' i).le)
      tendsto_natCast_atTop_atTop
  exact ⟨ψ ∘ ρ,hr,ht.comp hρ.tendsto_atTop,fun i => (Nat.cast_add_one_pos _).trans (hψ' _)⟩

theorem escape_poly (hd : ∀ i, grade d (u i))
    (h : ¬∃ B : ℝ, 0 < B ∧ ∀ i, coeffNorm (u i) ≤ B) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (P : RPoly), StrictMono φ ∧ Tendsto c atTop (𝓝 0) ∧
      PolyLimit d (fun i => C (c i) * u (φ i)) P ∧ coeffNorm P = 1 := by
  obtain ⟨ψ,hψ,ht,hp⟩ := escape_real h
  let c i := (coeffNorm (u (ψ i)))⁻¹
  have he (i) : coeffNorm (C (c i)*u (ψ i)) = 1 := by
    rw [coeffNorm_scale,abs_of_pos (inv_pos.mpr (hp i)),inv_mul_cancel₀ (hp i).ne']
  obtain ⟨ρ,P,hρ,hP⟩ := compact_poly (fun i => C (c i)*u (ψ i))
    (fun i => (hd _).scale _) zero_lt_one (fun i => (he i).le)
  refine ⟨_,c ∘ ρ,P,hψ.comp hρ,ht.inv_tendsto_atTop.comp hρ.tendsto_atTop,hP,?_⟩
  exact tendsto_nhds_unique (Converges.coeffNorm hP)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he _).symm))

theorem limit_of_compact {P : RPoly} (hd : ∀ i, grade d (u i))
    (h : ∃ B : ℝ, 0 < B ∧ ∀ i, coeffNorm (u i) ≤ B)
    (ht : ∀ (φ : ℕ → ℕ) (f : RPoly), Tendsto φ atTop atTop →
      PolyLimit d (fun i => u (φ i)) f → f = P) :
    PolyLimit d u P := by
  obtain ⟨B,hb,hh⟩ := h
  apply CoeffTendsto.in_grade _ (Eventually.of_forall fun i => grade_nat.mp (hd _))
  intro j
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,f,hψ,hf⟩ := compact_poly (u ∘ φ) (fun i => hd _) hb (fun i => hh _)
  rw [ht (φ ∘ ψ) f (hφ.comp hψ.tendsto_atTop) hf] at hf
  exact ⟨ψ,hf.coeffs j⟩

end CriticalFeedback.Dilation
