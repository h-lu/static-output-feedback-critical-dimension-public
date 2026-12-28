module

public import Solution.NormalizeEscape

/-! # Semicircle positivity and the unique monic extremizer -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation

theorem sc_add (f g : RPoly) : sc (f+g) = sc f+sc g := map_add scMap f g
theorem sc_sub (f g : RPoly) : sc (f-g) = sc f-sc g := map_sub scMap f g
theorem sc_neg (f : RPoly) : sc (-f) = -sc f := map_neg scMap f

theorem P_symm (n : ℕ) : dilHom (-1) (P n) = C (sign n) * P n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P,sign]
  | one => simp [P,sign]
  | more n h₀ h₁ =>
    rw [P,map_add,map_mul,h₁,h₀,dilHom_X,sign_step (n+1),sign_step]
    simp only [map_neg,map_one]
    ring

namespace Centered
variable {d : ℕ} {u : ℕ → RPoly} {D : RPoly} {q : ℕ → ℝ} {w : ℝ}

@[expose] def energy (q : ℝ) (D : RPoly) := sc (D * dilHom q⁻¹ D)

theorem energy_scale (q c : ℝ) (D : RPoly) :
    energy q (C c * D) = c^2 * energy q D := by
  rw [energy,energy,map_mul,dilHom_C,show C c * D * (C c * dilHom q⁻¹ D) =
    C (c^2) * (D*dilHom q⁻¹ D) by rw [map_pow];ring,sc_scale]

theorem energy_tendsto (hq : Tendsto q atTop (𝓝 w)) (hw : w ≠ 0) (hu : PolyLimit d u D) :
    Tendsto (fun i => energy (q i) (u i)) atTop (𝓝 (energy w D)) := by
  have hd : PolyLimit d (fun i => dilHom (q i)⁻¹ (u i)) (dilHom w⁻¹ D) :=
    (dilate_limit (hq.inv₀ hw) hu.coeffs).in_grade (hu.2.1.mono fun i hi =>
      grade_nat.mp ((grade_nat.mpr hi).dilHom _))
  exact (hu.prod hd).linear scMap

theorem energy_pos (h : D ≠ 0) : 0 < energy (-1) D := by
  have he : dilHom (-1:ℝ)⁻¹ D = D.comp (-X) := by simp [dilHom_def,dilate]
  rw [energy,he]
  apply sc_positive
  · exact mul_ne_zero h (fun e => h (by rw [← comp_neg_X_comp_neg_X D,e,zero_comp]))
  intro y
  change (axisHom y _).im = 0 ∧ 0 ≤ (axisHom y _).re
  rw [map_mul,axis_flip]
  simp [Complex.mul_conj,Complex.normSq_nonneg]

theorem energy_extremal (hd : grade d D) (ht : D.coeff d = 1) (he : energy (-1) D = 1) :
    D = P d := by
  by_contra hn
  have hh := energy_pos (sub_ne_zero.mpr hn)
  rw [energy,map_sub,sub_mul,mul_sub,mul_sub,sc_sub,sc_sub,sc_sub,
    show sc (D*dilHom (-1:ℝ)⁻¹ D) = 1 from he] at hh
  rw [show (-1:ℝ)⁻¹ = -1 by norm_num,P_symm,mul_left_comm D,mul_left_comm (P d),
    sc_scale,sc_scale,mul_comm D (P d),sc_top (grade_nat.mp hd),
    sc_top (grade_nat.mp (hd.dilHom (-1))),coeff_dilHom,ht,← sq,square_sc] at hh
  simp only [show (-1:ℝ)^d = sign d from rfl,mul_one,sign_sq] at hh
  norm_num at hh

theorem eventual_positive (d : ℕ) :
    ∀ᶠ q in 𝓝 (-1:ℝ), ∀ D, grade d D → D ≠ 0 → 0 < energy q D := by
  by_contra hh
  have hf := not_eventually.mp hh
  simp only [not_forall,not_lt] at hf
  obtain ⟨q,hq,h⟩ := frequently_iff_seq_forall.mp hf
  choose D hd hn he using h
  let a i := (coeffNorm (D i))⁻¹
  let u i := C (a i) * D i
  have hu (i) : coeffNorm (u i) = 1 := by
    rw [show u i = _ from rfl,coeffNorm_scale,abs_of_pos (inv_pos.mpr (coeffNorm_pos (hn i))),
      inv_mul_cancel₀ (coeffNorm_pos (hn i)).ne']
  obtain ⟨ψ,F,hψ,hF⟩ := compact_poly u (fun i => (hd i).scale _) zero_lt_one (fun i => (hu i).le)
  have hN : coeffNorm F = 1 := tendsto_nhds_unique (Converges.coeffNorm hF)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (hu _).symm))
  have hp := energy_pos (show F ≠ 0 from fun e => by simp [e] at hN)
  have ht := energy_tendsto (hq.comp hψ.tendsto_atTop) (by norm_num) hF
  obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds hp)).exists
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a (ψ i))) (he (ψ i))).not_gt
    (by rw [← energy_scale];exact hi)

end Centered
end CriticalFeedback.Dilation
