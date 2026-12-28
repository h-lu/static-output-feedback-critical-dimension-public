module

public import Solution.BackwardEnergy

/-! # Boundedness at a fixed dilation followed by convergence at reflection -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {q : ℝ} {x : ℕ → Sample (layout d)} {B : RPoly}

theorem normal.first_top (h : normal d q x) (hd : d.valid) (hq : validQ q)
    (hb : PolyLimit (top d) (monoSeq d q x) B) : B.coeff (top d) = 1 :=
  tendsto_nhds_unique (hb.coeffs _) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun _ => (h.mono_top hd hq _).symm))

theorem normal.first_energy (h : normal d q x) (hd : d.valid) (hq : validQ q)
    (hb : PolyLimit (top d) (monoSeq d q x) B) :
    energy q B = sign (top d) * (q⁻¹)^(top d) := by
  have he := h.limit_energy hd hq (c := fun _ => 1) (B := B) (by simpa using hb)
  rwa [h.first_top hd hq hb,one_pow,mul_one] at he

theorem normal.first_bound (h : normal d q x) (hd : d.valid) (hq : validQ q)
    (hp : ∀ D, grade (top d) D → D ≠ 0 → 0 < energy q D) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, coeffNorm (monoSeq d q x i) ≤ M := by
  by_contra hn
  obtain ⟨φ,c,F,hφ,hc,hF,hN⟩ := escape_poly (h.mono_grade hd hq) hn
  have he := (h.along hφ.tendsto_atTop).limit_energy hd hq (c := c) hF
  have hz : F.coeff (top d) = 0 := by
    apply tendsto_nhds_unique (hF.coeffs _)
    simp only [coeff_C_mul,h.mono_top hd hq,mul_one]
    exact hc
  have hv := hp F (grade_nat.mpr hF.1) (fun e => by simp [e] at hN)
  rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  exact hv.ne' he

theorem normal.first_exists (h : normal d q x) (hd : d.valid) (hq : validQ q)
    (hp : ∀ D, grade (top d) D → D ≠ 0 → 0 < energy q D) :
    ∃ (φ : ℕ → ℕ) (B : RPoly), StrictMono φ ∧
      PolyLimit (top d) (fun i => monoSeq d q x (φ i)) B ∧ B.Monic := by
  obtain ⟨M,hm,hb⟩ := h.first_bound hd hq hp
  obtain ⟨φ,B,hφ,hB⟩ := compact_poly _ (h.mono_grade hd hq) hm hb
  have he := (h.along hφ.tendsto_atTop).first_top hd hq (B := B) hB
  have hn := hB.1.antisymm (le_natDegree_of_ne_zero (he.trans_ne one_ne_zero))
  exact ⟨φ,B,hφ,hB,show B.coeff B.natDegree = 1 by rw [hn,he]⟩

variable {v : ℕ → ℝ} {p : ℕ → RPoly}

theorem energy_bound {a : ℝ} {m : ℕ} (hv : Tendsto v atTop (𝓝 (-1))) (hd : ∀ i, grade m (p i))
    (he : Tendsto (fun i => energy (v i) (p i)) atTop (𝓝 a)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, coeffNorm (p i) ≤ M := by
  by_contra hn
  obtain ⟨φ,c,F,hφ,hc,hF,hN⟩ := escape_poly hd hn
  have ht := energy_tendsto (hv.comp hφ.tendsto_atTop) (by norm_num) hF
  have hz : energy (-1) F = 0 := by
    have h₀ := (hc.pow 2).mul (he.comp hφ.tendsto_atTop)
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at h₀
    exact tendsto_nhds_unique ht (h₀.congr' (Eventually.of_forall fun i => (energy_scale _ _ _).symm))
  exact (energy_pos (show F ≠ 0 from fun e => by simp [e] at hN)).ne' hz

theorem energy_limit {m : ℕ} (hv : Tendsto v atTop (𝓝 (-1))) (hd : ∀ i, grade m (p i))
    (ht : ∀ i, (p i).coeff m = 1) (he : Tendsto (fun i => energy (v i) (p i)) atTop (𝓝 1)) :
    PolyLimit m p (P m) := by
  apply limit_of_compact hd (energy_bound hv hd he)
  intro φ f hφ hf
  apply energy_extremal (grade_nat.mpr hf.1)
  · exact tendsto_nhds_unique (hf.coeffs _) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (ht (φ i)).symm))
  · exact tendsto_nhds_unique (energy_tendsto (hv.comp hφ) (by norm_num) hf) (he.comp hφ)

theorem backwardLimits : BackwardLimits := by
  intro d hd _
  dsimp only
  constructor
  · obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (eventual_positive (top d))
    refine ⟨r,hr,fun q hq ha x hx => ?_⟩
    have hp := h (show q ∈ Metric.ball (-1:ℝ) r by simpa [Metric.mem_ball,Real.dist_eq] using ha)
    exact ⟨hx.first_bound hd hq hp,hx.first_exists hd hq hp⟩
  intro q x B h ht
  apply energy_limit ht (fun i => grade_nat.mpr (h i).2.2.1)
    (fun i => (h i).2.1.first_top hd (h i).1 (h i).2.2)
  have he := ((ht.inv₀ (by norm_num : (-1:ℝ) ≠ 0)).pow (top d)).const_mul (sign (top d))
  rw [show (-1:ℝ)⁻¹ = -1 by norm_num,show (-1:ℝ)^(top d) = sign (top d) from rfl,sign_sq] at he
  exact he.congr' (Eventually.of_forall fun i => ((h i).2.1.first_energy hd (h i).1 (h i).2.2).symm)

end CriticalFeedback.Dilation.Centered
