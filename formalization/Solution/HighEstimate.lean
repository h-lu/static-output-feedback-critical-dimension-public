module

public import Solution.FixedScale

/-! # Bounds for a fixed high coefficient after reflection -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {M : Moments ℝ a} {y χ : Weights a}

theorem moment_upper (a : ℕ) (e : Grades) (M : Moments ℝ a) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ f g : RPoly, f.natDegree ≤ e.g → g.natDegree ≤ e.M a →
      coeffNorm f = 1 → coeffNorm g = 1 →
      |applyMom a M (X^j*(f*g*dilate (-1) g))| ≤ B := by
  let ι := {u : RPoly × RPoly // u.1.natDegree ≤ e.g ∧ u.2.natDegree ≤ e.M a ∧
    coeffNorm u.1 = 1 ∧ coeffNorm u.2 = 1}
  let m (u : ι) := |applyMom a M (X^j*(u.val.1*u.val.2*dilate (-1) u.val.2))|
  suffices ∃ B : ℝ, 0 < B ∧ ∀ u, m u ≤ B by
    obtain ⟨B,hB,h⟩ := this
    exact ⟨B,hB,fun f g hf hg h₁ h₂ => h ⟨(f,g),hf,hg,h₁,h₂⟩⟩
  apply compact_bound
  intro u
  obtain ⟨φ,f,hφ,hf,_⟩ := compact_norm_one (u := fun i => (u i).val.1)
    (fun i => (u i).property.1) (fun i => (u i).property.2.2.1)
  obtain ⟨ψ,g,hψ,hg,_⟩ := compact_norm_one (u := fun i => (u (φ i)).val.2)
    (fun i => (u (φ i)).property.2.1) (fun i => (u (φ i)).property.2.2.2)
  have he := ((hf.coeffs.along hψ.tendsto_atTop).mul hg.coeffs).mul
    (dilate_limit (tendsto_const_nhds (x := (-1:ℝ))) hg.coeffs)
  have ht := moment_limit (tendsto_const_nhds (x := M)) ((CoeffTendsto.const _ (X^j)).mul he)
  exact ⟨_,_,hφ.comp hψ,ht.abs⟩

theorem high_estimate (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hr : Rule a M y χ)
    {k j : ℕ} (hk : k ≤ e.g+1) (hj : k ≤ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ v : Chart, v.ok a e y χ ρ (-1) →
      |v.high a e (-1) (j+1)| ≤ B * (ρ^k*v.core.T e a (-1) ρ) := by
  obtain ⟨δ,D,hδ,hd,hD,h⟩ := bounds a e M y χ ha hg hm hr
  obtain ⟨b,_,hb,_,hu⟩ := uniformCore a e ha hg
  obtain ⟨B,hB,hb'⟩ := moment_upper a e M j
  refine ⟨B+D/b,by positivity,?_⟩
  have hρ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
  filter_upwards [eventually_mem_nhdsWithin,hρ] with ρ hp ht
  change 0 < ρ at hp
  intro v hv
  have hl := ht.trans hd
  let T₀ := v.core.T e a (-1) ρ
  have ht' : b*ρ^(e.g+4*e.ℓ+4) ≤ T₀ :=
    (hu _ (by norm_num) _ hv.1).2.2.2.2.2 ρ hp hl
  have hpos : 0 < T₀ := (mul_pos hb (pow_pos hp _)).trans_le ht'
  by_cases hi : j+1 ≤ K₀ a
  · have hn := (h ρ (-1) hp ht (by simpa using hδ) v hv).1 (j+1) (by omega) hi
    rw [Nat.add_sub_cancel] at hn
    have he : D*ρ^(K₀ a) ≤ D/b * (ρ^k*T₀) := by
      calc
        _ ≤ D*ρ^(k+(e.g+4*e.ℓ+4)) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hp.le hl.le (by have := hg.gap_lt ha;omega)) hD.le
        _ = D/b * (ρ^k*(b*ρ^(e.g+4*e.ℓ+4))) := by rw [pow_add];field_simp
        _ ≤ _ := by gcongr
    have hx : |ρ^j * applyMom a M (X^j*dilate ρ (v.core.H e a (-1)))| ≤ B*(ρ^k*T₀) := by
      obtain ⟨f,g,hf,hd,hu,hv',hw⟩ := scaled_unit ha hv.1 hpos
      rw [hw,mul_left_comm (X^j),mom_scale,abs_mul,abs_mul,abs_of_pos (pow_pos hp _),
        abs_of_pos hpos,← mul_assoc,mul_comm B]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hl.le hj) hpos.le)
        (hb' f g hf hd hu hv') (abs_nonneg _) (by positivity)
    rw [add_mul,add_comm (B*_)]
    have hz := hn.trans he
    change |v.high a e (-1) (j+1)| ≤ D/b * (ρ^k*T₀) + B*(ρ^k*T₀)
    rw [abs_le] at hz hx ⊢
    constructor <;> linarith
  have hd' : (v.scaled a e (-1)).natDegree ≤ e.s₀+K₀ a :=
    (natDegree_C_mul_le _ _).trans hv.2.2.2.2.2.1
  rw [Chart.high,coeff_eq_zero_of_natDegree_lt (hd'.trans_lt (by omega)),abs_zero]
  change 0 ≤ (B+D/b)*(ρ^k*T₀)
  positivity

end CriticalFeedback.Reflection
