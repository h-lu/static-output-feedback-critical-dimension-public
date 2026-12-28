module

public import Solution.IndependentConditions

/-! # Triangular polynomial reconstruction of the constrained moments -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {F : Type} [Field F] {N : Moments F a} {U V : Polynomial F}

@[expose] def readCoord {n : ℕ} (b : Fin n → F) (i : ℕ) : F :=
  if h : i < n then b ⟨i,h⟩ else 0

@[expose] def freeCoord {n : ℕ} (b : Fin n → F) (d k : ℕ) : Fin (n-k) → F :=
  fun i => readCoord b (if i.val < d then i.val else i.val+k)

@[expose] def recoverCoord {n : ℕ} (d k : ℕ) (V : Polynomial F) (b : Fin (n-k) → F) :
    ℕ → ℕ → F
  | 0, _ => 0
  | r+1, t => if t < d then readCoord b t else
      if t < d+k then -∑ i ∈ range d, V.coeff i * recoverCoord (n := n) d k V b r (t-d+i)
      else readCoord b (t-k)

theorem readCoord_at {n : ℕ} (b : Fin n → F) (i : Fin n) : readCoord b i.val = b i := by
  simp [readCoord,i.isLt]

theorem mom_pow (N : Moments F a) (i : ℕ) :
    applyMom a N (X^i) = readCoord N i := by
  rw [applyMom,readCoord]
  split
  next h =>
    rw [sum_eq_single (⟨i,h⟩ : Fin (40*d a+1))]
    · simp
    · intro j _ hj
      rw [coeff_X_pow,ite_eq_right (fun h => hj (Fin.ext h)),mul_zero]
    simp
  next h =>
    apply sum_eq_zero
    intro j _
    rw [coeff_X_pow,ite_eq_right (by omega),mul_zero]

theorem mom_power_mul (N : Moments F a) (V : Polynomial F) (i : ℕ) :
    applyMom a N (X^i * V) =
      ∑ j ∈ range (V.natDegree+1), V.coeff j * readCoord N (i+j) := by
  change momMap a N _ = _
  conv_lhs => rw [V.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _),mul_sum,map_sum]
  · apply sum_congr rfl
    intro j _
    rw [mul_left_comm,← pow_add,← mom_pow]
    exact mom_scale _ _ _ _

theorem recover_correct {k n : ℕ} (hv : V.Monic) (hd : V.natDegree = n)
    (hk : n+k ≤ 40*d a+1) (hh : ∀ i < k, applyMom a N (X^i * V) = 0)
    (r t : ℕ) (ht : t < r) (ht' : t < 40*d a+1) :
    recoverCoord (n := 40*d a+1) n k V (freeCoord N n k) r t = readCoord N t := by
  induction r generalizing t with
  | zero => omega
  | succ r ih =>
    rw [recoverCoord]
    split
    next h =>
      rw [readCoord,dite_eq_left (by omega)]
      simp [freeCoord,h]
    next h =>
      split
      next h' =>
        have hm := hh (t-n) (by omega)
        rw [mom_power_mul,sum_range_succ,hv.coeff_natDegree,one_mul,hd,Nat.sub_add_cancel
          (le_of_not_gt h)] at hm
        rw [← neg_eq_iff_add_eq_zero.mpr hm]
        exact congrArg Neg.neg (sum_congr rfl fun i hi => by
          rw [mem_range] at hi
          rw [ih _ (by omega) (by omega)])
      next h' =>
        rw [readCoord,dite_eq_left (by omega)]
        simp only [freeCoord,ite_eq_right (show ¬t-k < n by omega),Nat.sub_add_cancel
          (show k ≤ t by omega)]

theorem recover_poly {ι : Type} {n k d : ℕ} {W : (ι → F) → Polynomial F}
    {b : (ι → F) → Fin (n-k) → F}
    (hW : ∀ i, IsPoly (fun x => (W x).coeff i)) (hb : ∀ i, IsPoly (fun x => b x i))
    (r t : ℕ) : IsPoly (fun x => recoverCoord (n := n) d k (W x) (b x) r t) := by
  have hv (i : ℕ) : IsPoly (fun x => readCoord (b x) i) := by
    by_cases h : i < n-k
    · simp only [readCoord,dite_eq_left h]
      exact hb _
    simp only [readCoord,dite_eq_right h]
    exact IsPoly.const _
  induction r generalizing t with
  | zero => exact IsPoly.const _
  | succ r ih =>
    simp only [recoverCoord]
    by_cases ht : t < d
    · simp only [ite_eq_left ht];exact hv _
    simp only [ite_eq_right ht]
    by_cases hk : t < d+k
    · simp only [ite_eq_left hk]
      exact IsPoly.neg (IsPoly.sum _ fun i => (hW i).mul (ih _))
    simp only [ite_eq_right hk]
    exact hv _

end CriticalFeedback.Reflection
