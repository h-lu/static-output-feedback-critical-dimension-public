module

public import Solution.DeletionIdentity
public import Solution.EvenOdd
public import Support.Variation

/-! # Derivatives of the two parity rows as coefficient selections -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n d : ℕ} {Y : Vec n}

theorem coeff_parity {π : ℕ} (h : π ≤ 1) (p : RPoly) (j : ℕ) :
    (parity π p).coeff j = p.coeff (2*j+π) := by
  interval_cases π <;> simp [parity]

theorem indexedRow.of_coeff (hy : gradeV d Y) (Z : Vec n) (a : ℕ → ℝ)
    (h : ∀ i j, (Z i).coeff j = a j * (Y i).coeff j) : indexedRow d Y Z := by
  refine ⟨a,fun i => ?_⟩
  ext j
  rw [h,finsetSum_coeff,sum_eq_single j]
  · rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro k _ hk
    rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hk),zero_mul]
  · intro hj
    have := gradeV_nat.mp hy i
    rw [mem_range] at hj
    rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt (by omega : (Y i).natDegree < j),mul_zero]

theorem indexedRow.deriv (hy : gradeV d Y) (π j : ℕ) (c : ℝ) (hπ : π ≤ 1) :
    indexedRow d Y (scaleV (X^(2*j+π)) (sqV (scaleV (C c) (deriv (part π Y) j)))) := by
  let r := 2*j+π
  apply indexedRow.of_coeff hy _ (fun k =>
    if r ≤ k ∧ (k-r)%2 = 0 then c * (((k-r)/2+j).descFactorial j : ℝ) else 0)
  intro i k
  change (X^r * sqSub (C c * (⇑derivative)^[j] (parity π (Y i)))).coeff k = _
  rw [coeff_X_pow_mul']
  split
  next hk =>
    rcases Nat.even_or_odd (k-r) with ⟨l,hl⟩|⟨l,hl⟩
    · rw [show k-r = 2*l by omega,coeff_sqSub_even,coeff_C_mul,coeff_iterate_derivative,
        nsmul_eq_mul,coeff_parity hπ,ite_eq_left (by omega),show 2*l/2 = l by omega,
        show 2*(l+j)+π = k by unfold r at *;omega,mul_assoc]
    · rw [hl,coeff_sqSub_odd,ite_eq_right (by omega),zero_mul]
  next hk => rw [ite_eq_right (by omega),zero_mul]

@[simp] theorem deriv_zero (Y : Vec n) : deriv Y 0 = Y := rfl

theorem deriv_succ (Y : Vec n) (j : ℕ) : deriv Y (j+1) = deriv (deriv Y j) 1 := by
  funext i
  simp [deriv,Function.iterate_succ_apply']

theorem deriv_add (Y : Vec n) (j k : ℕ) : deriv Y (j+k) = deriv (deriv Y j) k := by
  funext i
  simp only [deriv,Nat.add_comm j k,Function.iterate_add_apply]

theorem deriv_scale (Y : Vec n) (c : ℝ) (j : ℕ) :
    deriv (scaleV (C c) Y) j = scaleV (C c) (deriv Y j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [deriv_succ,ih,deriv_succ Y]
    funext i
    exact derivative_C_mul _ _

theorem test_scale_left (A : Form n) (Y Z : Vec n) (p : RPoly) :
    test A (scaleV p Y) Z = p * test A Y Z := by
  rw [test,test,insertV,show scaleV p Y = p • Y from rfl,smul_vecMul]
  exact scaleV_applyV _ _ _

theorem test_scale_right (A : Form n) (Y Z : Vec n) (p : RPoly) :
    test A Y (scaleV p Z) = p * test A Y Z := applyV_scaleV _ _ _

theorem insert_scale (A : Form n) (Y : Vec n) (p : RPoly) :
    insertV A (scaleV p Y) = scaleV p (insertV A Y) := smul_vecMul p Y A

theorem grade.stripTest {A : Form n} {Y Z : Vec n} {e : ℤ} {k r t : ℕ}
    (h : grade e (X^k * test A (scaleV (X^r) Y) (scaleV (X^t) Z))) :
    grade (e-k-r-t) (test A Y Z) := by
  rw [test_scale_left,test_scale_right] at h
  exact h.strip.strip.strip

end CriticalFeedback.Dilation
