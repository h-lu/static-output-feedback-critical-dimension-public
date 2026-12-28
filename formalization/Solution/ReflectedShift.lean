module

public import Solution.FlipField

/-! # Reflection and the shift on a finite or extended block -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
open Bridge

variable {s : ℕ}

theorem twist_left {q : ℝ} (hq : q ≠ 0) (c : ℝ) (i : ℕ) (x : RF) :
    twist q c i (twist q c 1 x) = twist q c (i+1) x := by
  induction i with
  | zero => rw [twist_zero hq]
  | succ i ih => rw [← twist_succ hq c i,ih,twist_succ hq]

theorem reflect_twist : twist (-1) 0 1 = flipHom := flip_as_twist.symm.trans flip_as_hom

theorem reflect_entry (s : ℕ) (b : ℕ → RF) (i j : Fin s) :
    reflectedMatrix s b i j = extension s b i.val j.val := by
  simp [reflectedMatrix,extension,diagSign,diagonal_mul,hankel,subdiags,mul_ite]

theorem shiftIdentities : ShiftIdentities := by
  intro s b i j
  rw [extension,extension,flip_as_hom,anti_step (by norm_num : (-1:ℝ) ≠ 0),reflect_twist,
    map_add,map_mul,flip_real]
  change sg (i+1) * _ + _ + (sg i * _ + _) = _
  rw [sg_succ]
  split_ifs <;> first | omega | rw [flip_t];ring | rw [map_zero];ring

@[expose] def smaller (s : ℕ) (b : ℕ → RF) (k : ℕ) : RF :=
  if k+2 < s+1 then -(flipHom (b (k+2))) else 0

theorem reflect_corner (s : ℕ) (b : ℕ → RF) :
    lowerCorner (reflectedMatrix (s+1) b) = reflectedMatrix s (smaller s b) := by
  apply Matrix.ext
  intro i j
  rw [lowerCorner,submatrix_apply,reflect_entry,reflect_entry,extension,extension]
  simp only [Fin.val_succ,Nat.succ_lt_succ_iff,Nat.add_sub_add_right]
  congr 1
  change sg (i.val+1) * _ = sg i.val * _
  rw [sg_succ,anti,anti,show i.val+1+(j.val+1) = i.val+j.val+2 by omega]
  split_ifs with h h'
  · rw [smaller,ite_eq_left h,← reflect_twist,twist_eq (by norm_num : (-1:ℝ) ≠ 0) 0 i.val,
      map_neg,← twist_eq,twist_left (by norm_num),neg_mul,mul_neg]
  · omega
  · rw [smaller,ite_eq_right h,twist_eq (by norm_num : (-1:ℝ) ≠ 0),map_zero,mul_zero,mul_zero]
  · simp

theorem reflect_last (b : ℕ → RF) (i : Fin s) :
    extension (s+1) b i.val (s+1) = 0 := by
  rw [extension,anti,ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero]

theorem reflect_step (b : ℕ → RF) (i : Fin s) (j : Fin (s+1)) :
    let A := reflectedMatrix (s+1) b
    A i.succ j + (A.map flipHom * (shift (s+1))ᵀ) i.castSucc j =
      t * (1 : Mat RF (s+1) (s+1)) i.castSucc j := by
  dsimp only
  have h := shiftIdentities (s+1) b i.val j.val
  rw [flip_as_hom] at h
  rw [reflect_entry,shift_right,Matrix.one_apply]
  have hj : i.castSucc = j ↔ i.val = j.val := Fin.ext_iff
  simp only [hj,mul_ite,mul_one,mul_zero]
  split_ifs with hj' h'
  · rw [Matrix.map_apply,reflect_entry]
    exact h.trans (ite_eq_left h')
  · rw [Matrix.map_apply,reflect_entry]
    exact h.trans (ite_eq_right h')
  · omega
  rw [show j.val+1 = s+1 by omega,reflect_last,map_zero,ite_eq_right (show i.val ≠ j.val by omega)] at h
  exact h

end CriticalFeedback.Dilation
