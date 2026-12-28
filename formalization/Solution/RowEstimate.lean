module

public import Solution.RowRecovery

/-! # Uniform recovery on the compact set of unit rows -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ} {P : RPoly} {k : ℕ}
  {U Y : Vec (layout d).n} {u y : ℕ → Vec (layout d).n}

structure UnitRow (d : Size) (w : Fin (ell d) → ℝ) (k : ℕ) where
  U : Vec (layout d).n
  Y : Vec (layout d).n
  data : RowHyp d w k U Y
  unit : normV Y = 1

theorem RowHyp.limit (hu : vlim (layout d).h u U) (hy : vlim (2*k+yDef d) y Y)
    (h : ∀ i, RowHyp d w k (u i) (y i)) : RowHyp d w k U Y := by
  refine ⟨hu.isometry (fun i => (h i).iso),hu.grade,hy.grade,?_,?_⟩
  · intro j hj
    exact ⟨((hu.part 0).apply (hy.deriv j)).coeffs.unique (CoeffTendsto.const _ 0)
      (Eventually.of_forall fun i => ((h i).lower j hj).1),
      ((hu.part 1).apply (hy.deriv j)).coeffs.unique (CoeffTendsto.const _ 0)
      (Eventually.of_forall fun i => ((h i).lower j hj).2)⟩
  intro j hj
  exact tendsto_nhds_unique (rowMoment_limit hu hy _ _) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => ((h i).higher j hj).symm))

theorem unitRow_compact (x : ℕ → UnitRow d w k) :
    ∃ (φ : ℕ → ℕ) (v : UnitRow d w k), StrictMono φ ∧
      vlim (layout d).h (fun i => (x (φ i)).U) v.U ∧
      vlim (2*k+yDef d) (fun i => (x (φ i)).Y) v.Y := by
  obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (x i).data.gu) (fun i => (x i).data.iso)
  obtain ⟨ψ,Y,hψ,hy⟩ := normV_compact zero_lt_one (fun i => (x (φ i)).data.gy)
    (fun i => (x _).unit.le)
  exact ⟨_,⟨U,Y,RowHyp.limit (hu.along hψ) hy (fun i => (x _).data),
    hy.unit (fun i => (x _).unit)⟩,hφ.comp hψ,hu.along hψ,hy⟩

@[expose] def contractions {n : ℕ} (U Y : Vec n) (k : ℕ) :=
  coeffNorm (applyV (part 0 U) (deriv Y k)) + coeffNorm (applyV (part 1 U) (deriv Y k))

theorem contractions_nonneg {n : ℕ} (U Y : Vec n) (k : ℕ) : 0 ≤ contractions U Y k :=
  add_nonneg (coeffNorm_nonneg _) (coeffNorm_nonneg _)

theorem contractions_scale (a : ℝ) :
    contractions U (scaleV (C a) Y) k = |a| * contractions U Y k := by
  simp only [contractions,deriv_scale,applyV_scaleV,coeffNorm_scale,mul_add]

theorem unit_estimate (hd : d.valid) (hm : d.moving) (hw : nodes d w) (k : ℕ)
    (hp : ∀ i, 0 < P.eval (w i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : UnitRow d w k,
      1 ≤ B * (contractions v.U v.Y k + |rowMoment d w P v.U v.Y k|) := by
  refine uniform_ratio _ _ (fun _ => add_nonneg (contractions_nonneg ..) (abs_nonneg _)) ?_
  intro x _ ht
  obtain ⟨φ,v,hφ,hu,hy⟩ := unitRow_compact x
  simp only [div_one,contractions] at ht
  have hr := Converges.coeffNorm ((hu.part 0).apply (hy.deriv k))
  have hs := Converges.coeffNorm ((hu.part 1).apply (hy.deriv k))
  have he := (rowMoment_limit (d := d) (w := w) hu hy P k).abs
  have hz := tendsto_nhds_unique ((hr.add hs).add he) (ht.comp hφ.tendsto_atTop)
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (coeffNorm_nonneg _)
    (coeffNorm_nonneg _)) (abs_nonneg _)).mp hz
  obtain ⟨h₃,h₄⟩ := (add_eq_zero_iff_of_nonneg (coeffNorm_nonneg _) (coeffNorm_nonneg _)).mp h₁
  have h := v.data.recover hd hm hw hp (coeffNorm_eq_zero.mp h₃) (coeffNorm_eq_zero.mp h₄)
    (abs_eq_zero.mp h₂)
  exact zero_ne_one (by simpa only [h,normV_zero] using v.unit)

theorem row_estimate (hd : d.valid) (hm : d.moving) (hw : nodes d w) (k : ℕ)
    (hp : ∀ i, 0 < P.eval (w i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ U Y, RowHyp d w k U Y → ∀ r, 0 ≤ r →
      |rowMoment d w P U Y k| ≤ r*normV Y → normV Y ≤ B * (contractions U Y k + r) := by
  obtain ⟨B,hb,ht⟩ := unit_estimate hd hm hw k hp
  refine ⟨B,hb,?_⟩
  intro U Y h r hr he
  rcases (normV_nonneg Y).eq_or_lt with hz|hn
  · rw [← hz]
    exact mul_nonneg hb.le (add_nonneg (contractions_nonneg ..) hr)
  have hh := ht ⟨U,_,h.scale (normV Y)⁻¹,by
    rw [normV_scale,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']⟩
  dsimp only at hh
  rw [contractions_scale,rowMoment_scale,abs_mul,abs_pow,abs_inv,abs_of_pos hn] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg _))) hb.le)
  rw [← one_mul (normV Y),← le_div_iff₀ hn]
  convert hu using 1
  field_simp

end CriticalFeedback.Dilation.Move

