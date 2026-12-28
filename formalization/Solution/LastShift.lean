module

public import Solution.TailInterpolation

/-! # The last G shift inserted into its deleted form -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n : ℕ} {s : Lists} {q : ℝ} {x : Sample s}

theorem sampleAt.MW_swap (hx : sampleAt s q x) (hs : s.valid) (Y Z : Vec s.n) :
    Dilation.test (MW s q x) Y Z = -Dilation.test (MW s q x) Z Y := by
  rw [hs.MW]
  apply mul_left_cancel₀ (pow_ne_zero (ν s.f (s.g-1)) (X_ne_zero (R := ℝ)))
  rw [mul_neg,delForm.test_eq _ _ hs.nG hx.1.1 hx.1.2.1,delForm.test_eq _ _ hs.nG hx.1.1 hx.1.2.1,
    del_swap _ _ hs.nG,mul_neg]

theorem sampleAt.MW_self (hx : sampleAt s q x) (hs : s.valid) (Y : Vec s.n) :
    Dilation.test (MW s q x) Y Y = 0 := by
  have he := hx.MW_swap hs Y Y
  apply mul_left_cancel₀ (show (2:RPoly) ≠ 0 by norm_num)
  rw [two_mul,mul_zero,add_eq_zero_iff_eq_neg]
  exact he

theorem last_shift_matrix (hs : s.valid) (x : Sample s) (q : ℝ) (Y : Vec s.n) :
    delMat s.f (s.g-1) q x.rows (step q x.rows.G s.g) Y = baseMat s.f s.g 1 q x.rows Y := by
  have hg := hs.2.1
  ext i j : 1
  simp only [delMat,baseMat,of_apply]
  split_ifs <;> first | rfl | omega | rw [show i.val-s.f+1 = s.g by omega]

theorem sampleAt.MW_last (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q) (hb : x.β = 1) :
    insertV (MW s q x) (step q x.rows.G s.g) =
      scaleV (X^(s.g-1)) (dil q (covector s q x)) := by
  have hg := hs.2.1
  have hn := hs.powG
  have hq' := pow_ne_zero s.pow hq.ne
  rw [hs.MW,hb,mul_one]
  funext i
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hq')
    (pow_ne_zero (ν s.f (s.g-1)) X_ne_zero))
  have he := hx.shift (unitV i)
  rw [applyV_unitV] at he
  rw [mul_assoc,delForm.insert_eq _ hs.nG hx.1.1 hx.1.2.1,last_shift_matrix hs,
    ← mul_assoc,← map_mul,mul_div_cancel₀ _ hq',← he,scaleV,
    ← mul_assoc _ (X^(s.g-1)),mul_assoc _ (X^(ν s.f (s.g-1))),← pow_add,
    show ν s.f (s.g-1)+(s.g-1) = s.pow by omega]

theorem test_add_left (A : Form n) (Y Z T : Vec n) :
    test A (Y+Z) T = test A Y T + test A Z T := by
  rw [test,test,test,insertV,add_vecMul,applyV_comm,applyV_add,applyV_comm T,applyV_comm T]
  rfl

theorem test_add_right (A : Form n) (Y Z T : Vec n) :
    test A T (Y+Z) = test A T Y + test A T Z := applyV_add _ _ _

theorem insert_sub (A : Form n) (Y Z : Vec n) :
    insertV A (Y-Z) = insertV A Y - insertV A Z := sub_vecMul A Y Z

theorem insert_sum {ι : Type} (s : Finset ι) (Y : ι → Vec n) (A : Form n) :
    insertV A (∑ i ∈ s, Y i) = ∑ i ∈ s, insertV A (Y i) := sum_vecMul _ _ _

theorem sampleAt.MW_fit (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q) (hb : x.β = 1)
    (a : Fin s.g → ℝ) :
    insertV (MW s q x) (∑ i, scaleV (C (a i)) (step q x.rows.G (i.val+1))) =
      scaleV (C (a (Move.lastIndex hs.2.1))) (scaleV (X^(s.g-1)) (dil q (covector s q x))) := by
  rw [insert_sum,sum_eq_single (Move.lastIndex hs.2.1)]
  · rw [insert_scale,show (Move.lastIndex hs.2.1).val+1=s.g from Nat.sub_add_cancel hs.2.1,
      hx.MW_last hs hq hb]
  · intro i _ hi
    have ht : i.val+1 < s.g := by
      have hn : i.val ≠ s.g-1 := fun e => hi (Fin.ext e)
      omega
    rw [insert_scale,(deletionIdentity s q x hs hq hx).2.2.2.2.2.2.2.2 _ (by omega) ht,scaleV_zero_vec]
  simp

end CriticalFeedback.Dilation
