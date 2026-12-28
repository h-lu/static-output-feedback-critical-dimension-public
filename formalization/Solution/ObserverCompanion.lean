module

public import Solution.ObserverBlocks

/-!
# Polynomial encoding and similarity invariance

Similarity is proved on the two extended block matrices. No inverse of a
frame block is used, and the equality is valid after extension of scalars.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Bridge
open Companion
variable {F : Type} [Field F] {m p n N : ℕ}

theorem extended_conjugate (S S' : PlantOver F m p) (T : Mat F (m*p) (m*p))
    (ht : T.det ≠ 0) (ha : S'.1 * T = T * S.1)
    (hb : S'.2.1 = T * S.2.1) (hc : S'.2.2 * T = S.2.2) (Y : BasisMat F m p) :
    extended S Y = extended S' Y := by
  let D := fromBlocks (T.map C) 0 0 (1 : Mat (Polynomial F) m m)
  have hd : D.det ≠ 0 := by
    dsimp only [D]
    rw [det_fromBlocks_zero₂₁, det_map_ring, det_one, mul_one]
    exact C_ne_zero.mpr ht
  have he : T.map C * S.1.charmatrix = S'.1.charmatrix * T.map C := by
    simp only [charmatrix,scalar_apply,← smul_one_eq_diagonal,RingHom.mapMatrix_apply,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.map_mul,ha]
  apply mul_left_cancel₀ hd
  conv_rhs => rw [mul_comm]
  rw [extended,extended,← Matrix.det_mul,← Matrix.det_mul]
  simp only [D,fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero,he,
    Matrix.neg_mul,Matrix.mul_neg,← Matrix.map_mul,hb,hc,Matrix.mul_assoc]

theorem extended_similar (S : PlantOver F m p) (T : Mat F (m*p) (m*p))
    (ht : T.det ≠ 0) (Y : BasisMat F m p) :
    extended S Y = extended (T * S.1 * T⁻¹,T * S.2.1,S.2.2 * T⁻¹) Y := by
  apply extended_conjugate S _ T ht _ rfl
  all_goals simp only [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.mul_one]

theorem companion_complex {S : Plant m p} {W : Mat RPoly m (m+p)}
    (hw : companionOf S W) (Y : BasisMat ℂ m p) :
    extended (Degree.complexPlant S) Y = planeDet (Degree.complexRows W) Y := by
  obtain ⟨hn,T,ht,hT,-⟩ := hw
  rw [← Degree.extended_complex_realization hn,hT]
  have hi : (T.map Complex.ofRealHom).det ≠ 0 := by
    rw [det_map_ring]
    exact (map_ne_zero_iff _ Complex.ofRealHom.injective).mpr ht
  apply extended_conjugate _ _ (T.map Complex.ofRealHom) hi
  all_goals
    simp only [show Complex.ofReal = ⇑Complex.ofRealHom from rfl, Degree.complexPlant,
      ← Matrix.map_mul, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),
      Matrix.mul_one]

/-- Specify arbitrary lower blocks and the fixed leading coefficient. -/
theorem encode_low (A : Mat ℝ (m*p) (m+p)) :
    ∃ W : Mat RPoly m (m+p), Normalized W ∧ low p W = A := by
  let U := beside (1 : Mat ℝ m m) (0 : Mat ℝ m p)
  let W : Mat RPoly m (m+p) := Matrix.of fun i j =>
    C (U i j) * X^p + ∑ k : Fin p,
      C (A ((pos m p).symm (Fin.revPerm k,i)) j) * X^k.val
  have he (i j) (k : ℕ) : (W i j).coeff k =
      (if k = p then U i j else 0) + ∑ l : Fin p,
        if k = l.val then A ((pos m p).symm (Fin.revPerm l,i)) j else 0 := by
    simp only [W,of_apply,coeff_add,finsetSum_coeff,coeff_C_mul_X_pow]
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro i j
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [he, ite_eq_right hk.ne', zero_add]
    exact Finset.sum_eq_zero fun l _ => ite_eq_right (l.isLt.trans hk).ne'
  · ext i j
    change (W i j).coeff p = U i j
    rw [he, ite_eq_left rfl, Finset.sum_eq_zero fun l _ => ite_eq_right l.isLt.ne', add_zero]
  · ext i j
    obtain ⟨⟨k,b⟩,rfl⟩ := (pos m p).symm.surjective i
    have hr : p - 1 - k.val = (Fin.revPerm k).val := by
      change _ = k.rev.val
      rw [Fin.val_rev]
      omega
    simp only [low, of_apply, Equiv.apply_symm_apply, hr, he, ite_eq_right (Fin.revPerm k).isLt.ne,
      zero_add, Fin.val_inj]
    simp

theorem companion_exists (hp : 0 < p) (S : Plant m p) (ho : (observability S).det ≠ 0) :
    ∃ W, companionOf S W := by
  obtain ⟨T,L,ht,ha,hc⟩ := conjugating_blocks hp S ho
  obtain ⟨W,hw,hl⟩ := encode_low (beside L (-(T * S.2.1)))
  have h₁ : left (low p W) = L := by rw [hl]; ext i j; simp [left,beside]
  have h₂ : right (low p W) = -(T * S.2.1) := by rw [hl]; ext i j; simp [right,beside]
  have he : realization W = (T * S.1 * T⁻¹,T * S.2.1,S.2.2 * T⁻¹) := by
    rw [realization_eq,plant,h₁,h₂,ha,hc,neg_neg]
  refine ⟨W,hw,T,ht,he,fun Y _ => ?_⟩
  rw [extended_similar S T ht,← he,realization_eq,companion_realization W hw.1 hw.2]

end CriticalFeedback.Bridge
