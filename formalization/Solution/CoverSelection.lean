module

public import Solution.CoverPower

/-! # Laurent factors for a choice of one term in each response row -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {m : ℕ}
abbrev Choice (i : Fin m) := Option (Fin (i.val/2+1))

@[expose] def component (q c ε : ℝ) (H : Generators m) (i : Fin m) (z : Choice i)
    (j : Fin m) : RF :=
  match z with
  | none => pull (entry q c ε i.val (H.F j))
  | some l => algebraMap ℝ RF (sign i.val) * (if l.val = 0 then t else cover) *
    pull (entry q c ε (m-1-i.val+2*l.val) (H.G j))

theorem component_sum (q c ε : ℝ) (H : Generators m) (i j : Fin m) :
    rowValue m q c ε i (H.F j) (H.G j) = ∑ z, component q c ε H i z j := by
  rw [Fintype.sum_option,Fin.sum_univ_succ]
  simp only [component,Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,ite_false,ite_true,mul_zero,
    add_zero,rowValue,mul_add,Finset.mul_sum,mul_assoc]
  rw [← Fin.sum_univ_eq_sum_range]

theorem summand_component (d : Size) (q c ε : ℝ) (H : Generators d.m) (z : Selection d.m) :
    summand d q c ε H z =
      t ^ (d.L-d.a) * (Matrix.of fun i j => component q c ε H i (z i) j).det := by
  unfold summand
  congr 2
  ext i j
  rcases Option.eq_none_or_eq_some (z i) with h|⟨l,h⟩ <;> simp [component,h]

theorem response_expansion (d : Size) (q c ε : ℝ) (H : Generators d.m) :
    response d q c ε H = ∑ z, summand d q c ε H z := by
  rw [response,show (fun (i j : Fin d.m) => rowValue d.m q c ε i (H.F j) (H.G j)) =
      (fun i j => ∑ z, component q c ε H i z j) from funext fun i => funext fun j =>
        component_sum q c ε H i j,rows_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (summand_component _ _ _ _ _ _).symm

@[expose] def exponent (i : Fin m) (z : Choice i) : ℕ :=
  match z with
  | none => 0
  | some j => if j.val = 0 then 1 else 0

@[expose] def shiftCost (i : Fin m) (z : Choice i) : ℕ :=
  match z with
  | none => 0
  | some j => if j.val = 0 then 0 else 1

@[expose] def factor (i : Fin m) (z : Choice i) : ℝ :=
  if z.isNone then 1 else sign i.val

@[expose] def shiftTotal (z : Selection m) := ∑ i, exponent i (z i)
@[expose] def factorTotal (z : Selection m) := ∏ i, factor i (z i)
@[expose] def coverFactor (i : Fin m) (z : Choice i) : RF :=
  algebraMap ℝ RF (factor i z) * (t ^ exponent i z * cover ^ shiftCost i z)

theorem shift_total (z : Selection m) :
    firstCount z + shiftTotal z + corrections z = m := by
  rw [firstCount,shiftTotal,corrections,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
  intro i _
  unfold exponent
  cases z i with
  | none => simp
  | some j => by_cases h : j.val = 0 <;> simp [h]

theorem product_factors (z : Selection m) :
    ∏ i, coverFactor i (z i) = algebraMap ℝ RF (factorTotal z) *
      (t ^ shiftTotal z * cover ^ corrections z) := by
  simp only [coverFactor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    factorTotal,shiftTotal,map_prod]
  rfl

theorem chosen_component (z : Selection m) (q c ε : ℝ) (H : Generators m)
    (i j : Fin m) :
    component q c ε H i (z i) j = coverFactor i (z i) *
      pullHom (selected q c ε H (takes z) (orders z) i j) := by
  change _ = coverFactor i (z i) * pull _
  simp only [selected,of_apply,rowAt,orders,baseIndex,increments,takes]
  rcases Option.eq_none_or_eq_some (z i) with e|⟨l,e⟩
  · simp [component,coverFactor,factor,exponent,shiftCost,e]
  · by_cases h : l.val = 0 <;> simp [component,coverFactor,factor,exponent,shiftCost,h,e]

@[expose] def weighted (q c ε : ℝ) (H : Generators m) (z : Selection m) : RPoly :=
  C (factorTotal z) * X^corrections z * (selected q c ε H (takes z) (orders z)).det

@[expose] def weightDegree (d : Size) (z : Selection d.m) : ℕ := d.L - d.a + shiftTotal z

theorem summand_factored (d : Size) (q c ε : ℝ) (H : Generators d.m) (z : Selection d.m) :
    summand d q c ε H z = t ^ weightDegree d z * pullHom (weighted q c ε H z) := by
  let A := selected q c ε H (takes z) (orders z)
  have he : (Matrix.of fun i j => component q c ε H i (z i) j) =
      Matrix.of fun i j => coverFactor i (z i) * A.map pullHom i j :=
    Matrix.ext (chosen_component _ _ _ _ _)
  rw [summand_component,he,Matrix.det_mul_column,product_factors,weighted,map_mul,map_mul,map_pow,pullHom_X,
    pullHom_C,RingHom.map_det,RingHom.mapMatrix_apply,weightDegree,pow_add]
  unfold A
  ring

end CriticalFeedback.Dilation

