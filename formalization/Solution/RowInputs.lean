module

public import Solution.BilinearBounds

/-! # The four limiting rows satisfy the hypotheses of uniform recovery -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ} {γ : ℝ} {z : SecondData (layout d)}
  {k : ℕ} {Y : Vec (layout d).n} {b c e : RPoly}

theorem second.Ugrade {u : Bool} (h : second d γ u z) : gradeV (layout d).h z.v.U := by
  obtain ⟨_,_,h⟩ := h
  exact h.2.2.1.1.grade

theorem second.row_hyp (h : second d γ false z) (hd : d.valid) (hm : d.moving) (hw : nodes d w)
    (hy : atRow z.v Y k) : RowHyp d w k z.v.U Y := by
  obtain ⟨hu,_,_,_,hl,_⟩ := endpoints d hd hm _ _ _ h
  refine ⟨hu,h.Ugrade,(h.row_bound hd hm hy).mono (by omega),hl _ _ hy,?_⟩
  intro j hj
  obtain ⟨hA,hD,hB,hC,_⟩ := weightedTests d hd hm _ _ h w hw
  rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hA j hj.le
  · exact hB j hj
  · exact hC j hj
  exact hD j hj.le

theorem weighted_estimate (hd : d.valid) (hm : d.moving) (hw : nodes d w) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z → ∀ Y, atRow z.v Y k → ∀ r, 0 ≤ r →
      |weighted d w z.v.R z.v.S (deriv Y k)| ≤ r*normV Y →
      normV Y ≤ B*(contractions z.v.U Y k + r) := by
  obtain ⟨B,hb,h⟩ := row_estimate hd hm hw k (hw.weight_pos hd hm)
  exact ⟨B,hb,fun _ _ hz _ hy => h _ _ (hz.row_hyp hd hm hw hy)⟩

theorem second.contr_A (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    contractions z.v.U z.v.rows.A (nA (layout d)) = coeffNorm (E d) := by
  obtain ⟨_,_,_,_,_,_,hr,_,hs,_⟩ := reducedForms d hd hm _ _ h
  change coeffNorm (applyV z.v.R z.v.Astar) + coeffNorm (applyV z.v.S z.v.Astar) = _
  rw [hr,hs,coeffNorm_zero,add_zero]

theorem second.contr_B (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    contractions z.v.U z.v.rows.B (nB (layout d)) = coeffNorm (E d) := by
  obtain ⟨_,_,_,_,_,_,_,hs,_,hr,_⟩ := reducedForms d hd hm _ _ h
  change coeffNorm (applyV z.v.R z.v.Bstar) + coeffNorm (applyV z.v.S z.v.Bstar) = _
  rw [hr,hs,coeffNorm_zero,zero_add]

theorem columns.contr_C (h : columns d z.v b c e) :
    contractions z.v.U z.v.rows.C (nC (layout d)) = coeffNorm c + coeffNorm e := by
  change coeffNorm (applyV z.v.R z.v.Cstar) + coeffNorm (applyV z.v.S z.v.Cstar) = _
  have ht := h.2.2.2
  split at ht
  · rw [ht.1,ht.2.1,coeffNorm_neg,coeffNorm_X_mul,add_comm]
  rw [ht.1,ht.2.1,coeffNorm_neg]

theorem columns.contr_D (h : columns d z.v b c e) :
    contractions z.v.U z.v.rows.D (nD (layout d)) = coeffNorm b + coeffNorm e := by
  change coeffNorm (applyV z.v.R z.v.Dstar) + coeffNorm (applyV z.v.S z.v.Dstar) = _
  have ht := h.2.2.2
  split at ht
  · rw [ht.2.2.1,ht.2.2.2.1]
  rw [ht.2.2.1,ht.2.2.2.1,add_comm]

theorem small_contr (h : second d γ false z) (hd : d.valid) (hm : d.moving) :
    if d.e = 1 then
      contractions z.v.U z.v.rows.C (nC (layout d)) =
        coeffNorm (applyV z.v.S z.v.Cstar) + coeffNorm (applyV z.v.S z.v.Dstar)
    else
      contractions z.v.U z.v.rows.D (nD (layout d)) =
        coeffNorm (applyV z.v.S z.v.Cstar) + coeffNorm (applyV z.v.S z.v.Dstar) := by
  obtain ⟨b,c,e,hc⟩ := h.columns hd hm
  have ht := hc.2.2.2
  split
  next ho =>
    rw [ite_eq_left ho] at ht
    rw [hc.contr_C,ht.2.1,ht.2.2.2.1]
  next ho =>
    rw [ite_eq_right ho] at ht
    rw [hc.contr_D,ht.2.1,ht.2.2.2.1,coeffNorm_neg,add_comm]

theorem parity_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      normV z.v.R ≤ B ∧ normV z.v.S ≤ B ∧ normV z.v.S^lam d ≤ B := by
  obtain ⟨A,ha,hr⟩ := part_bound (layout d).n (layout d).h 0
  obtain ⟨B,hb,hs⟩ := part_bound (layout d).n (layout d).h 1
  refine ⟨A+B+1,by positivity,?_⟩
  intro γ z h
  have hu := (endpoints d hd hm _ _ _ h).1
  have h₀ : normV z.v.R ≤ A := hr _ h.Ugrade hu
  have h₁ : normV z.v.S ≤ B := hs _ h.Ugrade hu
  refine ⟨by linarith,by linarith,?_⟩
  rcases lam_cases hd hm with he|he
  · rw [he,pow_zero];linarith
  rw [he,pow_one];linarith

end CriticalFeedback.Dilation.Move

