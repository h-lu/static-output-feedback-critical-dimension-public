module

public import Solution.ListFrames
public import Support.Reflection

/-! # Coefficient frames in the two reflected rows -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ}

theorem sizes (ha : 1 ≤ a) :
    p a = 2*d a - 1 ∧ n a = 2*r a+1 ∧ N a = 2*(d a+1) ∧
    r a = 2*L a ∧ r a = 3*d a - 2 ∧ 2 ≤ L a ∧ d a < r a := by
  unfold N n p r d L
  omega

@[expose] def pairSplit (ha : 1 ≤ a) :
    Fin (d a+1) ⊕ Fin (d a+1) ≃ Fin (N a) :=
  finSumFinEquiv.trans (finCongr (by have := (sizes ha).2.2.1; omega))

@[expose] def blockF (ha : 1 ≤ a) (Y : Three a) : Mat ℝ (d a+1) 3 :=
  Y.submatrix (pairSplit ha ∘ Sum.inl) id
@[expose] def blockG (ha : 1 ≤ a) (Y : Three a) : Mat ℝ (d a+1) 3 :=
  Y.submatrix (pairSplit ha ∘ Sum.inr) id

theorem first_val (ha : 1 ≤ a) (i : Fin (d a+1)) :
    (pairSplit ha (.inl i)).val = i.val := rfl
theorem second_val (ha : 1 ≤ a) (i : Fin (d a+1)) :
    (pairSplit ha (.inr i)).val = d a+1+i.val := rfl

theorem F_eq (ha : 1 ≤ a) (Y : Three a) (j : Fin 3) :
    F a Y j = column (blockF ha Y) j := by
  unfold F
  erw [← (pairSplit ha).sum_comp,Fintype.sum_sum_type]
  simpa [topBasis,first_val,second_val,blockF,show ∀ i : Fin (d a+1), i.val ≤ d a from
    fun i => Nat.le_of_lt_succ i.isLt,show ∀ i : Fin (d a+1), ¬ d a+1+i.val ≤ d a from
    fun _ => by omega] using (col_translate (blockF ha Y) j 0).symm

theorem G_eq (ha : 1 ≤ a) (Y : Three a) (j : Fin 3) :
    G a Y j = column (blockG ha Y) j := by
  unfold G
  erw [← (pairSplit ha).sum_comp,Fintype.sum_sum_type]
  simpa [bottomBasis,first_val,second_val,blockG,show ∀ i : Fin (d a+1), i.val ≤ d a from
    fun i => Nat.le_of_lt_succ i.isLt,show ∀ i : Fin (d a+1), ¬ d a+1+i.val ≤ d a from
    fun _ => by omega] using (col_translate (blockG ha Y) j 0).symm

theorem F_bound (ha : 1 ≤ a) (Y : Three a) : rowBound (d a) (F a Y) := by
  intro j; rw [F_eq ha];exact col_degree _ _
theorem G_bound (ha : 1 ≤ a) (Y : Three a) : rowBound (d a) (G a Y) := by
  intro j; rw [G_eq ha];exact col_degree _ _

theorem frame_iff_pair (ha : 1 ≤ a) (Y : Three a) :
    Frame Y ↔ PairFrame a (F a Y) (G a Y) := by
  rw [frame_split Y (blockF ha Y) (blockG ha Y) (pairSplit ha)
    (fun _ _ => rfl) (fun _ _ => rfl), PairFrame]
  simp only [F_bound ha,G_bound ha,true_and,combination_zero,dot,Function.comp_apply,
    F_eq ha,G_eq ha,mul_comm]

theorem pair_uniq (ha : 1 ≤ a) (Y Z : Three a) (hf : F a Y = F a Z) (hg : G a Y = G a Z) :
    Y = Z := by
  have hu : blockF ha Y = blockF ha Z :=
    col_inj fun j => by rw [← F_eq ha,← F_eq ha,hf]
  have hv : blockG ha Y = blockG ha Z :=
    col_inj fun j => by rw [← G_eq ha,← G_eq ha,hg]
  ext i j
  obtain ⟨k,rfl⟩ := (pairSplit ha).surjective i
  cases k with
  | inl k => exact congrFun (congrFun hu k) j
  | inr k => exact congrFun (congrFun hv k) j

theorem pairCoordinates : PairCoordinates := by
  intro a ha
  obtain ⟨hp,hn,hN,_⟩ := sizes ha
  refine ⟨hp,hn,hN,frame_iff_pair ha,fun f g hf hg => ?_⟩
  let Y : Three a := (Matrix.fromRows (coefficients (d a) f)
    (coefficients (d a) g)).submatrix (pairSplit ha).symm id
  have he : f = F a Y := by
    have h : blockF ha Y = coefficients (d a) f := by ext i j;simp [blockF,Y]
    funext j
    rw [F_eq ha,h,col_coefficients _ (gradeV_nat.mpr hf)]
  have ht : g = G a Y := by
    have h : blockG ha Y = coefficients (d a) g := by ext i j;simp [blockG,Y]
    funext j
    rw [G_eq ha,h,col_coefficients _ (gradeV_nat.mpr hg)]
  exact ⟨Y,⟨he,ht⟩,fun Z hz => pair_uniq ha _ _ (hz.1.symm.trans he) (hz.2.symm.trans ht)⟩

end CriticalFeedback.Reflection
