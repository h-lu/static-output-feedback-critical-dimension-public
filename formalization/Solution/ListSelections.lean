module

public import Solution.ListGrades

/-! # Selections from the two lists and their excess in the degree estimate -/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation

variable {k l m : ℕ} {d : Size}

@[expose] def initial (k : ℕ) (i : Fin m) : Bool := decide (i.val < k)
@[expose] def catIndices (I : Fin k → ℕ) (J : Fin l → ℕ) (i : Fin m) :=
  if hi : i.val < k then I ⟨i.val,hi⟩
  else if hj : i.val-k < l then J ⟨i.val-k,hj⟩ else 0

theorem initial_card (h : k+l = m) : (front (initial (m := m) k)).card = k := by
  subst m
  rw [front,card_filter,Fin.sum_univ_add]
  simp [initial]

theorem cat_sum (I : Fin k → ℕ) (J : Fin l → ℕ) (h : k+l = m) :
    ∑ i : Fin m, catIndices I J i = (∑ i, I i) + ∑ j, J j := by
  subst m
  rw [Fin.sum_univ_add]
  simp [catIndices]

theorem list_as_selected (h : k+l = m) (q c ε : ℝ) (H : Generators m)
    (I : Fin k → ℕ) (J : Fin l → ℕ) :
    listMinor q c ε H I J = (selected q c ε H (initial k) (catIndices I J)).det := by
  apply congrArg Matrix.det
  ext i j
  by_cases hi : i.val < k
  · simp [selected,initial,catIndices,rowAt,hi]
  · have hj : i.val-k < l := by omega
    simp [selected,initial,catIndices,rowAt,hi,hj]

theorem list_grade (hd : d.valid) (q c ε : ℝ) (H : Generators d.m)
    (hf : gradeV d.D H.F) (hg : gradeV d.dG H.G) (I : Fin k → ℕ) (J : Fin l → ℕ)
    (h : k+l=d.m) :
    grade (gradeBound d ((k:ℤ)-d.a) (excess k l I J)) (listMinor q c ε H I J) := by
  have he := sizes (initial (m := d.m) k)
  rw [initial_card h,Fintype.card_fin] at he
  have hu := selected_grade q c ε hd hf hg (initial k) (catIndices I J) (initial_card h)
    (Nat.add_left_cancel (he.trans h.symm))
  rw [list_as_selected h,excess,← Nat.cast_sum,← Nat.cast_add,← cat_sum I J h]
  exact hu

theorem selected_inj {q c ε : ℝ} {H : Generators m} {f : Fin m → Bool} {r : Fin m → ℕ}
    (h : (selected q c ε H f r).det ≠ 0) :
    Set.InjOn r (front f) ∧ Set.InjOn r (back f) := by
  have he (i j) (hf : f i = f j) (hr : r i = r j) : i = j := by
    by_contra hn
    exact h (Matrix.det_zero_of_row_eq hn (by funext t; simp [selected,hf,hr]))
  exact ⟨fun i hi j hj => he i j ((mem_front.mp hi).trans (mem_front.mp hj).symm),
    fun i hi j hj => he i j ((mem_back.mp hi).trans (mem_back.mp hj).symm)⟩

@[expose] def takes (z : Selection m) (i : Fin m) : Bool := (z i).isNone
@[expose] def baseIndex (z : Selection m) (i : Fin m) : ℕ :=
  if takes z i then i.val else m-1-i.val
@[expose] def increments (z : Selection m) (i : Fin m) : ℕ :=
  match z i with
  | none => 0
  | some j => j.val
@[expose] def orders (z : Selection m) (i : Fin m) := baseIndex z i + 2 * increments z i

theorem front_count (z : Selection m) : (front (takes z)).card = firstCount z :=
  card_filter _ _

theorem back_count (z : Selection m) : (back (takes z)).card = m-firstCount z := by
  have h := sizes (takes z)
  rw [Fintype.card_fin,front_count] at h
  omega

theorem base_inj (z : Selection m) :
    Set.InjOn (baseIndex z) (front (takes z)) ∧ Set.InjOn (baseIndex z) (back (takes z)) := by
  constructor <;> intro i hi j hj he
  · simp only [baseIndex,mem_front.mp hi,mem_front.mp hj,ite_true] at he
    exact Fin.ext he
  · simp only [baseIndex,mem_back.mp hi,mem_back.mp hj,Bool.false_eq_true,ite_false] at he
    exact Fin.ext (by omega)

theorem corrections_le (z : Selection m) : corrections z ≤ ∑ i, increments z i := by
  apply sum_le_sum
  intro i _
  unfold increments
  cases z i with
  | none => simp
  | some j =>
    change (if j.val = 0 then 0 else 1) ≤ j.val
    split <;> omega

theorem orders_bound (z : Selection m) :
    ν (firstCount z) (m-firstCount z) + 2 * corrections z ≤ ∑ i, orders z i := by
  simp only [orders,sum_add_distrib,← mul_sum]
  exact Nat.add_le_add (lower_both _ _ (base_inj z).1 (base_inj z).2
    (front_count z) (back_count z)) (Nat.mul_le_mul_left _ (corrections_le z))

theorem orders_lt (z : Selection m) (i : Fin m) : orders z i < m := by
  unfold orders baseIndex takes increments
  cases z i with
  | none => simp
  | some j => simp;omega

theorem orders_min (z : Selection d.m) (hk : firstCount z = d.a)
    (hs : ∑ i, orders z i ≤ ν d.a (d.m-d.a)) : z = topSelection d := by
  have hF := lower_indices _ _ (base_inj z).1
  have hG := lower_indices _ _ (base_inj z).2
  rw [front_count,hk] at hF
  rw [back_count,hk] at hG
  simp only [orders,sum_add_distrib,← mul_sum] at hs
  rw [← sum_parts (takes z) (baseIndex z),ν] at hs
  have hf := hF.2 (by omega)
  have hg := hG.2 (by omega)
  have hz : ∑ i, increments z i = 0 := by omega
  funext i
  have hi : increments z i = 0 := Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _) |>.mp hz i (mem_univ _)
  unfold topSelection
  cases he : z i with
  | none =>
    have he' := hf i (by simp [takes,he])
    simp only [baseIndex,takes,he,Option.isNone_none,ite_true] at he'
    simp [he']
  | some j =>
    have he' := hg i (by simp [takes,he])
    simp [baseIndex,takes,he] at he'
    simp [increments,he] at hi
    simp [show ¬ i.val < d.a by omega,hi]

end CriticalFeedback.Dilation

