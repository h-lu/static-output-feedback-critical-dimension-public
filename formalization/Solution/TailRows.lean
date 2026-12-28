module

public import Solution.LastShift

/-! # The two parity factorial rows and their interpolating shifts -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℝ} {x : Sample s}

@[expose] def aC (s : Lists) : ℝ := 2^(nC s)*(-2)^(s.g%2)

theorem aC_ne (s : Lists) : aC s ≠ 0 := by unfold aC; positivity

theorem C_scale (s : Lists) (q : ℝ) (x : Sample s) :
    (rowTable s q x).C = scaleV (C (aC s*δ q^nC s)) (part (s.g%2) x.rows.G) := by
  dsimp only [rowTable,aC,Ze,Zo]
  split
  next h =>
    rw [h,pow_zero,mul_one,show nD s = nC s by unfold nD nC;omega,scaleV_mul,map_mul]
  next h =>
    rw [show s.g%2 = 1 by omega,pow_one,pow_succ,mul_neg,scaleV_mul,map_mul]

theorem D_scale (s : Lists) (q : ℝ) (x : Sample s) :
    (rowTable s q x).D = scaleV (C (2^nC s*δ q^nD s)) (part (1-s.g%2) x.rows.G) := by
  dsimp only [rowTable,Ze,Zo]
  split
  next h =>
    rw [h,Nat.sub_zero,show nD s = nC s by unfold nD nC;omega,scaleV_mul,map_mul]
  next h => rw [show 1-s.g%2 = 0 by omega,scaleV_mul,map_mul]

@[expose] def tailRow (s : Lists) (G : Vec s.n) (m : ℕ) :=
  scaleV (X^(s.g+2*m)) (sqV (deriv (part (s.g%2) G) (nC s+m)))

theorem tailRow_coeff (s : Lists) (G : Vec s.n) (m k : ℕ) (i : Fin s.n) :
    (tailRow s G m i).coeff k = tailWeight s m k * (G i).coeff k := by
  have hn : nC s = s.g/2 := rfl
  change (X^(s.g+2*m)*sqSub ((⇑derivative)^[nC s+m] (parity (s.g%2) (G i)))).coeff k = _
  rw [coeff_X_pow_mul',tailWeight]
  split
  next hk =>
    rcases Nat.even_or_odd (k-(s.g+2*m)) with ⟨l,hl⟩|⟨l,hl⟩
    · rw [show k-(s.g+2*m) = 2*l by omega,coeff_sqSub_even,coeff_iterate_derivative,nsmul_eq_mul,
        coeff_parity (by omega),ite_eq_left (by omega),show l+(nC s+m) = k/2 by omega,
        show 2*(k/2)+s.g%2=k by omega]
    · rw [hl,coeff_sqSub_odd,ite_eq_right (by omega),zero_mul]
  next hk =>
    split
    next hp => rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul]
    rw [zero_mul]

theorem tailRow_scale (s : Lists) (q : ℝ) (x : Sample s) (m : ℕ) :
    scaleV (X^(s.g+2*m)) (sqV (deriv (rowTable s q x).C (nC s+m))) =
      scaleV (C (aC s*δ q^nC s)) (tailRow s x.rows.G m) := by
  rw [C_scale,deriv_scale,tailRow,scaleV_comm]
  funext i
  simp only [scaleV,sqV,Function.comp_apply,sqSub_mul,sqSub_C]

@[expose] def interpRow (s : Lists) (q : ℝ) (G : Vec s.n) (m : ℕ) :=
  ∑ i, scaleV (C (fit s q m i)) (step q G (i.val+1))

@[expose] def residualRow (s : Lists) (q : ℝ) (G : Vec s.n) (m : ℕ) :=
  tailRow s G m - interpRow s q G m

theorem residual_coeff (s : Lists) (q : ℝ) (G : Vec s.n) (m k : ℕ) (i : Fin s.n) :
    (residualRow s q G m i).coeff k = remWeight s q m k * (G i).coeff k := by
  rw [residualRow,Pi.sub_apply,coeff_sub,tailRow_coeff,remWeight,sub_mul,interpRow,
    Finset.sum_apply,finsetSum_coeff,dotProduct,sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  change (C (fit s q m j) * dilHom (q^(j.val+1)) (G i)).coeff k = _
  rw [coeff_C_mul,coeff_dilHom,← pow_mul,← mul_assoc]
  rfl

theorem residual_grade (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) (m : ℕ) :
    gradeV (jBase s) (residualRow s q x.rows.G m) := by
  refine gradeV_nat.mpr fun i => natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [residual_coeff]
  by_cases hl : k ≤ s.dG
  · rw [remWeight_zero hs hq _ hk hl,zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (gradeV_nat.mp hx.1.2.1 i)
    (lt_of_not_ge hl)),mul_zero]

end CriticalFeedback.Dilation.Move

