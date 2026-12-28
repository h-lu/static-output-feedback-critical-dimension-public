module

public import Solution.GraphBasis

/-! # Shift and determinant of the twisted Hankel block -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
variable {r m : ℕ} {q c : ℝ}

theorem shift_left (A : Mat RF r m) (i : Fin r) (j : Fin m) :
    (shift r * A) i j = if h : i.val+1 < r then A ⟨i.val+1,h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [sum_eq_single_of_mem _ (mem_univ (⟨i.val+1,h⟩ : Fin r))]
    · simp [shift]
    intro k _ hk
    rw [shift,of_apply,ite_eq_right (fun e => hk (Fin.ext e.symm)),zero_mul]
  exact sum_eq_zero fun k _ => by rw [shift,of_apply,ite_eq_right (by omega),zero_mul]

theorem shift_right (A : Mat RF m r) (i : Fin m) (j : Fin r) :
    (A * (shift r)ᵀ) i j = if h : j.val+1 < r then A i ⟨j.val+1,h⟩ else 0 := by
  have he := shift_left Aᵀ j i
  rw [← transpose_transpose (A * _),transpose_mul,transpose_transpose,transpose_apply,he]
  rfl

theorem anti_step (hq : q ≠ 0) (c : ℝ) (r : ℕ) (b : ℕ → RF) (i j : ℕ) :
    anti r b q c (i+1) j = twist q c 1 (anti r b q c i (j+1)) := by
  rw [anti,anti,show i+1+j = i+(j+1) by omega]
  split_ifs
  · exact (twist_succ hq _ _ _).symm
  rw [twist_eq hq,map_zero]

theorem hankel_reverse (r : ℕ) (b : ℕ → RF) (q c : ℝ) :
    ((hankel r b q c).submatrix id Fin.revPerm).det =
      ∏ i : Fin r, twist q c i.val (b (r-1)) := by
  rw [det_of_isUpperTriangular]
  · refine prod_congr rfl fun i _ => ?_
    simp only [submatrix_apply,id_eq,Fin.revPerm_apply,hankel,of_apply,anti,Fin.val_rev]
    rw [ite_eq_left (by omega),show i.val + (r-(i.val+1)) = r-1 by omega]
  intro i j hij
  change j < i at hij
  simp only [submatrix_apply,id_eq,Fin.revPerm_apply,hankel,of_apply,anti,Fin.val_rev]
  rw [ite_eq_right (by omega)]

theorem hankelShift : HankelShift := by
  intro r b q c hq
  dsimp only
  constructor
  · apply Matrix.ext
    intro i j
    rw [shift_left,shift_right]
    split_ifs with hi hj
    · exact anti_step hq.1.ne c r b i.val j.val
    · simp only [hankel,of_apply,anti,ite_eq_right (show ¬ i.val+1+j.val < r by omega)]
    · simp only [hankel,of_apply,Matrix.map_apply,anti,ite_eq_right (show ¬ i.val+(j.val+1) < r
        by omega),twist_eq hq.1.ne,map_zero]
    · rfl
  have ht := hankel_reverse r b q c
  rw [det_permute'] at ht
  rw [← (mul_ne_zero_iff_left (sign_cast_ne_zero (R := RF) Fin.revPerm)),ht,prod_ne_zero_iff]
  constructor
  · intro h
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    simpa only [twist_zero hq.1.ne] using h ⟨0,Nat.pos_of_ne_zero hr⟩ (mem_univ _)
  rintro (rfl|h) i _
  · exact i.elim0
  rw [twist_eq hq.1.ne]
  exact (map_ne_zero_iff _ (twisted _ _ _).injective).mpr h

end CriticalFeedback.Dilation
