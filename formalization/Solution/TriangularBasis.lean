module

public import Solution.TriangularIdentity

/-! # The complete odd part in the reversed basis -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem basis_first (ha : 1 ≤ a) (hg : e.ok a) (i : Fin e.ℓ) :
    (basisOdd a e i).coeff (2*i.val+1) = 1 ∧
    ∀ k < 2*i.val+1, (basisOdd a e i).coeff k = 0 := by
  have h := (hg.basis_bounds ha).2.2.1
  have hi := i.isLt
  unfold Grades.gap at h
  constructor
  · rw [basisOdd,coeff_reflect,revAt_le (by omega),
      show e.M a-1-(2*i.val+1) = e.M a-2-2*i.val by omega,T_top]
  intro k hk
  rw [basisOdd,coeff_reflect,revAt_le (by omega),coeff_eq_zero_of_natDegree_lt (by
    rw [T_degree];omega)]

theorem negArg_sum {ι : Type} (s : Finset ι) (F : ι → RPoly) :
    negArg (∑ i ∈ s, F i) = ∑ i ∈ s, negArg (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,negArg_add,ih,sum_insert hi]

theorem negArg_reverse {d : ℕ} (hd : Even d) (p : RPoly) (hp : p.natDegree ≤ d) :
    negArg (reflect d p) = reflect d (negArg p) := by
  have h := Dilation.reflect_dilHom (by norm_num : (-1 : ℝ) ≠ 0) (Dilation.grade_nat.mpr hp)
  rw [hd.neg_one_pow,map_one,one_mul,inv_neg,inv_one,Dilation.dilHom_def,
    Dilation.dilHom_def,dil_minus,dil_minus] at h
  exact h.symm

theorem odd_piece {d : ℕ} (hd : Even d) {i : ℕ} (hi : i ≤ d) (b : ℝ) :
    C (1/2 : ℝ) * (C b*reflect d (T i) - negArg (C b*reflect d (T i))) =
      if Even i then 0 else C b * reflect d (T i) := by
  rw [negArg_mul,negArg_C,negArg_reverse hd _ ((T_degree _).le.trans hi)]
  split
  next h => rw [T_even_eq h,negArg_hat,sub_self,mul_zero]
  next h =>
    have hh := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    have hk : negArg (T i) = -T i := by
      rw [T,hh,pow_one,negArg_mul,negArg_X,negArg_hat,neg_mul]
    rw [hk,reflect_neg,mul_neg,sub_neg_eq_add,← two_mul,← mul_assoc,← C_ofNat 2,← map_mul]
    norm_num

theorem Core.ok.odd_basis {x : Core} (hx : x.ok e) (ha : 1 ≤ a) (hg : e.ok a) (he : Even e.ℓ) :
    ∃ b : Fin e.ℓ → ℝ, C (1/2 : ℝ)*(x.barY e a (-1)-negArg (x.barY e a (-1))) =
      ∑ i, C (b i)*basisOdd a e i := by
  obtain ⟨c,hc,hy,_⟩ := core_expansion ha hg hx (-1)
  have hb := hg.basis_bounds ha
  have hm : e.M a = e.p₀ a + 2*e.ℓ+3 := by unfold Grades.gap at hb;omega
  have hp := hg.p_even ha he
  have hd : Even (e.M a-1) := Nat.even_iff.mpr (by omega)
  let u : Fin e.ℓ → Fin (e.M a) := fun i => ⟨e.M a-2-2*i.val,by omega⟩
  have hi : Function.Injective u := by
    intro i j h
    have h' := congrArg Fin.val h
    dsimp [u] at h'
    exact Fin.ext (by omega)
  refine ⟨fun i => c (u i),?_⟩
  rw [barY,hy,reflect_finsetSum]
  simp only [reflect_C_mul]
  rw [negArg_sum,← sum_sub_distrib,mul_sum,← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_of_injective u hi
  · intro i h
    rw [odd_piece hd (by omega)]
    split
    · rfl
    next h' =>
      by_cases hn : c i = 0
      · rw [hn,map_zero,zero_mul]
      have hc' := (hc _ hn).1
      rw [firstIndex,ite_eq_left he,ite_eq_right h'] at hc'
      rw [Nat.even_iff] at h'
      exfalso
      apply h
      exact ⟨⟨(e.M a-2-i.val)/2,by omega⟩,Fin.ext (by dsimp [u];omega)⟩
  intro i
  rw [odd_piece hd (by omega),ite_eq_right (by rw [Nat.even_iff];dsimp [u];omega)]
  rfl

end CriticalFeedback.Reflection
