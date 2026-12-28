module

public import Solution.ScaledDivisibility

/-! # A uniform bound on the normalized right hand side of the finite divisibility -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {e : Grades} {x : Core} {lam β : ℝ} {u : RPoly}

theorem scaledDiv.reduce (h : scaledDiv a e x lam u β) (hb : β ≠ 0) :
    x.D a lam ∣ C β⁻¹ * (u*dilate lam u*x.w) - C (factorβ a e lam)*x.Y a lam := by
  have he := dvd_mul_of_dvd_right h (C β⁻¹)
  rw [mul_sub,← mul_assoc (C β⁻¹) (C _),← map_mul,mul_left_comm β⁻¹,
    inv_mul_cancel₀ hb,mul_one] at he
  exact he

structure BetaData (a : ℕ) (e : Grades) where
  x : CoreBox e
  u : RPoly
  β : ℝ
  hd : u.natDegree ≤ e.s₀+K₀ a
  hn : coeffNorm u = 1
  h : scaledDiv a e x.v x.lam u β

theorem uniform_beta (ha : 1 ≤ a) (hg : e.ok a) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : BetaData a e, |v.β| ≤ B := by
  apply uniform_bound
  intro v hv ht
  have hb : Tendsto (fun i => (v i).β⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,abs_inv] using ht
  obtain ⟨φ,z,hφ,hz,hl⟩ := CoreBox.compact (fun i => (v i).x)
  obtain ⟨ψ,U,hψ,hu,_⟩ := compact_norm_one (u := fun i => (v (φ i)).u)
    (n := e.s₀+K₀ a) (fun i => (v _).hd) (fun i => (v _).hn)
  have hh := hz.along hψ.tendsto_atTop
  have hq := hl.comp hψ.tendsto_atTop
  have hx := Eventually.of_forall (fun i => (v (φ (ψ i))).x.core) (f := atTop)
  have hd := hh.D ha hx hq
  have hy := hh.Y ha hx hq
  have hf := (hu.prod (dilated_limit hu hq)).prod hh.2.2.2
  have hr := hf.scaled (hb.comp (hφ.comp hψ).tendsto_atTop)
  have hk := hy.scaled (hq.mul ((hq.pow (e.M a)).pow 2))
  obtain ⟨hn,hY⟩ := z.core.DY_ne ha hg z.ne
  have he := dvd_limit hd.coeffs (hr.sub hk) hn (Eventually.of_forall fun i =>
    (v (φ (ψ i))).h.reduce (abs_pos.mp (hv _)))
  rw [map_zero,zero_mul,zero_sub] at he
  have hn' : z.lam*(z.lam^(e.M a))^2 ≠ 0 :=
    mul_ne_zero z.ne (pow_ne_zero _ (pow_ne_zero _ z.ne))
  have hdeg := natDegree_le_of_dvd he (neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hn') hY))
  rw [natDegree_neg,natDegree_C_mul hn',(z.core.degrees ha hg z.ne).2.2] at hdeg
  omega

theorem beta_bound (ha : 1 ≤ a) (hg : e.ok a) :
    ∃ B : ℝ, 0 < B ∧ ∀ (lam : ℝ), |lam+1| ≤ 1/2 → ∀ (y χ : Weights a) (ρ : ℝ) (v : Chart),
      v.ok a e y χ ρ lam → 0 < v.normN a e lam → |v.β| ≤ B*(v.normN a e lam)^2 := by
  obtain ⟨B,hB,h⟩ := uniform_beta ha hg
  refine ⟨B,hB,fun lam hl y χ ρ v hv hn => ?_⟩
  let z : CoreBox e := ⟨v.core,lam,hv.1,hl⟩
  have he := h ⟨z,_,_,normalize_degree hv,normalize_unit hn,normalize_div hv z.ne⟩
  change |v.β / v.normN a e lam^2| ≤ B at he
  rw [abs_div,abs_of_pos (pow_pos hn _)] at he
  exact (div_le_iff₀ (pow_pos hn _)).mp he

end CriticalFeedback.Reflection
