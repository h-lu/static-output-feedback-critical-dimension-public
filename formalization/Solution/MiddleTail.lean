module

public import Solution.PlaneTransform

/-! # The trailing graph in the original coordinates -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
open Bridge
variable {s : ℕ} {l : Block}

@[expose] def middleY (s : ℕ) (l : Block) (b : ℕ → RF) :=
  unadjust t (middle s l b)

@[expose] def tailCoeff (l : Block) (b : ℕ → RF) (i : ℕ) :=
  if i < l.r then sg l.i * b i else 0

theorem middleX (l : Block) (b : ℕ → RF) (x y : Fin s) :
    upper (middleY s l b) x y = if l.i ≤ y.val ∧ x = y then 1 else 0 := by
  simp only [middleY,unadjust,middle,upper_stack,of_apply]

theorem middleCorrection (l : Block) (b : ℕ → RF) (x y : Fin s) :
    (subdiags s 1 * upper (middle s l b)) x y =
      if l.i ≤ y.val ∧ y.val < x.val ∧ (x.val-y.val)%2 = 1 then 1 else 0 := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem y (mem_univ _)]
  · simp only [middle,upper_stack,of_apply,subdiags,and_true]
    split_ifs <;> first | omega | simp
  intro k _ hk
  simp [middle,hk]

theorem middleV (l : Block) (b : ℕ → RF) (x y : Fin s) :
    lower (middleY s l b) x y =
      sg x.val * (if y.val < l.i then (if x = y then 1 else 0)
        else if l.i ≤ x.val then anti l.r b (-1) 0 (x.val-l.i) (y.val-l.i) else 0) +
      if l.i ≤ y.val ∧ y.val < x.val ∧ (x.val-y.val)%2 = 1 then t else 0 := by
  rw [middleY,unadjust,lower_stack,Matrix.add_apply,diagSign,diagonal_mul,Matrix.smul_apply,
    smul_eq_mul,middleCorrection]
  simp only [middle,lower_stack,of_apply,sg,mul_ite,mul_one,mul_zero]

theorem middle_early (b : ℕ → RF) (x : Fin s) (hx : x.val < l.i) (y : Fin s) :
    upper (middleY s l b) x y = 0 ∧
    lower (middleY s l b) x y = if x = y then sg x.val else 0 := by
  rw [middleX,middleV]
  split_ifs <;> first | omega | simp

theorem tail_anti {n : ℕ} (b : ℕ → RF) (hr : l.r ≤ n) (x y : ℕ) :
    sg x * anti n (tailCoeff l b) (-1) 0 x y =
      sg (l.i+x) * anti l.r b (-1) 0 x y := by
  rw [anti,anti,sg_mul]
  split_ifs with h h'
  · have hn : (-1:ℝ) ≠ 0 := by norm_num
    have he : twisted hn 0 x (sg l.i) = sg l.i := by rw [← twist_eq,sg,twist_real hn]
    rw [tailCoeff,ite_eq_left h',twist_eq hn,map_mul,he,← mul_assoc,mul_comm (sg x)]
  · rw [tailCoeff,ite_eq_right h',twist_eq (by norm_num : (-1:ℝ) ≠ 0),map_zero,mul_zero,mul_zero]
  · omega
  · simp

theorem middle_tail (b : ℕ → RF) (hl : l.i+l.r+l.k = s) :
    let f := window (show l.i+(s-l.i) ≤ s by omega)
    (upper (middleY s l b)).submatrix f f = 1 ∧
    (lower (middleY s l b)).submatrix f f = reflectedMatrix (s-l.i) (tailCoeff l b) := by
  intro f
  have hf (x : Fin (s-l.i)) : (f x).val = l.i+x.val := rfl
  constructor
  · apply Matrix.ext
    intro x y
    rw [submatrix_apply,middleX,Matrix.one_apply]
    have := hf x
    have := hf y
    split_ifs <;> first | omega | rfl
  apply Matrix.ext
  intro x y
  rw [submatrix_apply,middleV,reflect_entry,extension,hf,hf,ite_eq_right (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    ← tail_anti (n := s-l.i) b (by omega)]
  rw [sg]
  congr 1
  split_ifs <;> first | rfl | omega

end CriticalFeedback.Dilation
