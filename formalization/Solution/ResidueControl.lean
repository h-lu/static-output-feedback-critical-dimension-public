module

public import Solution.ColumnBounds

/-! # Signs and uniform bounds for the three normalized column entries -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ}

theorem pair_nonneg {x y : ℝ} (hp : 0 < x+y) (hm : 0 ≤ x*y) : 0 ≤ x ∧ 0 ≤ y := by
  constructor
  · by_contra! hx
    exact hm.not_gt (mul_neg_of_neg_of_pos hx (by linarith))
  by_contra! hy
  exact hm.not_gt (mul_neg_of_pos_of_neg (by linarith) hy)

theorem Family.residues (y : Family d) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (i : Fin (ell d)) :
    let t := w i
    let β := residue d y.b t
    let χ := residue d y.c t
    let η := residue d y.e t
    if d.e = 1 then β*χ = -t*η^2 ∧ β+χ = pVal d t ∧ 0 ≤ β ∧ 0 ≤ χ
    else β*χ = -η^2 ∧ χ+t*β = pVal d t ∧ β ≤ 0 ∧ 0 ≤ χ := by
  have he := y.node hd hm hw i
  have hp := hw.p_pos hd hm i
  have hn := hw.negative hd hm i
  dsimp only at he ⊢
  split
  next ho =>
    rw [ite_eq_left ho] at he
    have h₁ : residue d y.b (w i) * residue d y.c (w i) = -w i * residue d y.e (w i)^2 := by
      rw [residue,residue,residue,div_mul_div_comm,he.1,div_pow,← sq,← mul_div_assoc]
    have h₂ : residue d y.b (w i) + residue d y.c (w i) = pVal d (w i) := by
      rw [residue,residue,← add_div,he.2,pVal]
    exact ⟨h₁,h₂,pair_nonneg (hp.trans_eq h₂.symm)
      (h₁.symm ▸ mul_nonneg (neg_pos.mpr hn).le (sq_nonneg _))⟩
  next ho =>
    rw [ite_eq_right ho] at he
    have h₁ : residue d y.b (w i) * residue d y.c (w i) = -residue d y.e (w i)^2 := by
      rw [residue,residue,residue,div_mul_div_comm,he.1,div_pow,← sq,neg_div]
    have h₂ : residue d y.c (w i) + w i * residue d y.b (w i) = pVal d (w i) := by
      rw [residue,residue,← mul_div_assoc,← add_div,he.2,pVal]
    obtain ⟨hc,hb⟩ := pair_nonneg (hp.trans_eq h₂.symm) (by
      rw [mul_comm, mul_assoc,h₁]
      exact mul_nonneg_of_nonpos_of_nonpos hn.le (neg_nonpos.mpr (sq_nonneg _)))
    exact ⟨h₁,h₂,le_of_not_gt (fun h => hb.not_gt (mul_neg_of_neg_of_pos hn h)),hc⟩

theorem residueControl : ResidueControl := by
  intro d hd hm
  obtain ⟨B,hB,h⟩ := column_bound hd hm
  refine ⟨B,hB,?_⟩
  intro γ z hz b c e hc
  let y : Family d := ⟨γ,z,b,c,e,hz,hc⟩
  exact ⟨h y,fun _ hw => y.residues hd hm hw⟩

end CriticalFeedback.Dilation.Move
