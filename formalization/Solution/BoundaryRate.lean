module

public import Solution.TailLimit

/-! # Separation of the dimension-dependent boundary factors from the actual rows -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℝ} {x : Sample s}

@[expose] def tailFactor (s : Lists) (ω : ℕ) : ℝ :=
  if matching s ω then aC s else 2^nC s

@[expose] def tailColumn (s : Lists) (ω : ℕ) (v : Values s) :=
  if matching s ω then v.rows.C else v.rows.D

@[expose] def tailProjection (s : Lists) (ω : ℕ) (v : Values s) : ℝ :=
  ∑ i, (v.U i).coeff (s.h-1+ω) * (tailColumn s ω v i).coeff ((jBase s-ω)/2)

@[expose] def tailRate (s : Lists) (ω : ℕ) (q : ℝ) : ℝ :=
  (sign s.g / q^s.pow * aC s^2 * q^(upperSum s-1+ω) / tailFactor s ω) *
    (δ q^tailOrder s ω * (tailMatrix s q ω).det / (vander s q).det)

theorem tailFactor_ne (s : Lists) (ω : ℕ) : tailFactor s ω ≠ 0 := by
  unfold tailFactor
  split
  · exact aC_ne s
  positivity

theorem tailColumn_coeff (s : Lists) (ω : ℕ) (q : ℝ) (x : Sample s) (i : Fin s.n) :
    (tailColumn s ω (valuesAt s q x) i).coeff ((jBase s-ω)/2) =
      tailFactor s ω * δ q^bandOrder s ω * (x.rows.G i).coeff (jBase s-ω) := by
  dsimp only [tailColumn,valuesAt,tailFactor,bandOrder]
  by_cases h : matching s ω
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,C_scale]
    simp only [scaleV,part,Function.comp_apply,coeff_C_mul,coeff_parity (show s.g%2 ≤ 1 by omega)]
    unfold matching at h
    rw [show 2*((jBase s-ω)/2)+s.g%2 = jBase s-ω by omega]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,D_scale]
  simp only [scaleV,part,Function.comp_apply,coeff_C_mul,coeff_parity (show 1-s.g%2 ≤ 1 by omega)]
  unfold matching at h
  rw [show 2*((jBase s-ω)/2)+(1-s.g%2) = jBase s-ω by omega]

theorem tailProjection_eq (s : Lists) (ω : ℕ) (q : ℝ) (x : Sample s) :
    tailProjection s ω (valuesAt s q x) =
      tailFactor s ω * δ q^bandOrder s ω *
        (applyV (covector s q x) (constV (vCoeff x.rows.G (jBase s-ω)))).coeff (s.h-1+ω) := by
  rw [tailProjection,applyV,finsetSum_coeff,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [tailColumn_coeff]
  simp only [valuesAt,constV,vCoeff,Function.comp_apply,coeff_mul_C,mul_left_comm]

theorem tailRate_eq (s : Lists) (ω : ℕ) (hq : validQ q) (x : Sample s) :
    tailRate s ω q * tailProjection s ω (valuesAt s q x) =
      sign s.g / q^s.pow * aC s^2 * δ q^(2*(nC s:ℤ)-1) * tailTerm s q x ω := by
  rw [tailProjection_eq,tailRate,tailTerm,tailOrder,zpow_sub₀ hq.delta,zpow_natCast]
  have hf := tailFactor_ne s ω
  have hd := hq.delta
  field_simp

theorem tailRate_limit (hs : s.valid) (ho : Odd s.g → Odd (jBase s)) (ω : ℕ) :
    HasTailLimit (matching s ω) (tailRate s ω) := by
  obtain ⟨c,hc,hz⟩ := tail_limit hs ho ω
  have ht := (((tendsto_const_nhds (x := sign s.g)).div (punctured_id.pow s.pow)
    (by positivity)).mul_const (aC s^2)).mul (punctured_id.pow (upperSum s-1+ω))
  refine ⟨_,(ht.div_const (tailFactor s ω)).mul hc,?_⟩
  intro h
  rw [hz h,mul_zero]

end CriticalFeedback.Dilation.Move

