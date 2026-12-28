module

public import Solution.HighLaw
public import Support.ChartBounds

/-! # The monic shifted Chebyshev basis and its lowering recursion -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a i j : ℕ} {e : Grades}

theorem hat_monic (i : ℕ) : (hat i).Monic := by
  rw [hat,← C_ofNat 3]
  exact (S_shape _).1.comp (monic_X_pow_add_C _ (by decide)) (by rw [natDegree_X_pow_add_C];decide)

theorem T_monic (i : ℕ) : (T i).Monic := (monic_X_pow _).mul (hat_monic _)

theorem T_degree (i : ℕ) : (T i).natDegree = i := by
  rw [T,natDegree_mul (monic_X_pow _).ne_zero (hat_monic _).ne_zero,natDegree_X_pow,hat_degree]
  omega

theorem T_top (i : ℕ) : (T i).coeff i = 1 := by
  simpa only [T_degree] using (T_monic i).coeff_natDegree

theorem lower_degree (i : ℕ) : (lowerT i).natDegree ≤ i-2 := by
  rw [lowerT]
  split <;> simp [T_degree]

theorem T_even (i : ℕ) : T (2*i) = hat i := by simp [T]
theorem T_odd (i : ℕ) : T (2*i+1) = X*hat i := by
  rw [T,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega,pow_one]

theorem T_next (h : Even i) : X*T i = T (i+1) := by
  obtain ⟨j,hj⟩ := h
  rw [hj,← two_mul,T_even,T_odd]

theorem T_even_eq (h : Even i) : T i = hat (i/2) := by
  rw [T,Nat.even_iff.mp h,pow_zero,one_mul]

theorem lower_next (h : Even i) (hi : 2 ≤ i) : X*lowerT i = lowerT (i+1) := by
  simp only [lowerT,ite_eq_right (show ¬i < 2 by omega),ite_eq_right (show ¬i+1 < 2 by omega)]
  rw [T_next (Nat.even_iff.mpr (by have := Nat.even_iff.mp h;omega)),show i-2+1=i+1-2 by omega]

theorem hat_recur (j : ℕ) : hat (j+2) = (X^2+3)*hat (j+1) - hat j := by
  rw [hat,show S (j+2) = X*S (j+1)-S j from rfl,sub_comp,mul_comp,X_comp];rfl

theorem T_recur (h : Even i) (hi : 2 ≤ i) : X^2*T i = T (i+2) - C 3*T i + T (i-2) := by
  obtain ⟨j,hj⟩ := h
  let k := j-1
  rw [show i = 2*(k+1) by unfold k;omega,show 2*(k+1)+2=2*(k+2) by omega,
    show 2*(k+1)-2=2*k by omega,T_even,T_even,T_even,hat_recur,C_ofNat]
  ring

theorem lower_recur (h : Even i) (hi : 4 ≤ i) :
    X^2*lowerT i = lowerT (i+2) - C 3*lowerT i + lowerT (i-2) := by
  simp only [lowerT,ite_eq_right (show ¬i < 2 by omega),ite_eq_right (show ¬i+2 < 2 by omega),
    ite_eq_right (show ¬i-2 < 2 by omega)]
  rw [T_recur (Nat.even_iff.mpr (by have := Nat.even_iff.mp h;omega)) (by omega),
    show i-2+2=i+2-2 by omega]

theorem Grades.ok.basis_bounds (h : e.ok a) (ha : 1 ≤ a) :
    2 ≤ e.p₀ a ∧ e.p₀ a+e.ℓ = 2*L a-2 ∧ e.p₀ a+e.gap = e.M a-1 ∧
      e.M a = 2*L a+1+e.ℓ := by
  obtain ⟨hb,he,_⟩ := h
  unfold Grades.p₀ Grades.M Grades.gap L r
  unfold d at *
  omega

theorem first_bound (e : Grades) (a i : ℕ) : e.p₀ a ≤ firstIndex a e i :=
  Nat.le_add_right _ _

theorem first_even (hg : e.ok a) (ha : 1 ≤ a) (h : Even i)
    (hi : e.p₀ a ≤ i) : firstIndex a e i ≤ i := by
  have := (hg.basis_bounds ha).2.1
  unfold firstIndex
  simp only [Nat.even_iff] at *
  split_ifs <;> omega

theorem first_odd (hg : e.ok a) (ha : 1 ≤ a) (h : Even i)
    (hi : e.p₀ a+1 ≤ i) : firstIndex a e (i+1) ≤ i+1 := by
  have := (hg.basis_bounds ha).2.1
  unfold firstIndex
  simp only [Nat.even_iff] at *
  split_ifs <;> omega

end CriticalFeedback.Reflection
