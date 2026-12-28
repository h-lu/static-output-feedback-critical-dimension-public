module

public import Solution.MinorGrades

/-! # Polynomial exterior coordinates after an affine shear -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
variable {n m : ℕ} {k : ℤ} {w : RF} {A E : Mat RF n n}

@[expose] def ExtGrade (k : ℤ) (w : RF) (Y : Mat RF m n) : Prop :=
  ∀ I : Fin n → Fin m, RGrade k (w * (Y.submatrix I id).det)

theorem stack_slot {R : Type} (A B : Mat R n m) (b : Bool) (x : Fin n) (j : Fin m) :
    stack A B (slot b x) j = if b then A x j else B x j := by
  cases b
  · exact stack_bottom _ _ _ _
  exact stack_top _ _ _ _

theorem beside_slot {R : Type} (A B : Mat R m n) (b : Bool) (x : Fin m) (j : Fin n) :
    beside A B x (slot b j) = if b then A x j else B x j := by
  cases b
  · exact beside_right _ _ _ _
  exact beside_left _ _ _ _

theorem AllMinors.augment (h : AllMinors k w A) :
    ExtGrade k w (stack (1 : Mat RF n n) A) := by
  intro I
  let M := (stack (1 : Mat RF n n) A).submatrix I id
  by_cases hn : M.det = 0
  · change RGrade k (w * M.det)
    rw [hn,mul_zero];exact RGrade.zero _
  choose b x hx using fun i => slot_surj (I i)
  let s := back b
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  have he (i) : (∃ j, e j = i) ↔ b i = false := by
    change i ∈ Set.range e ↔ _
    rw [show Set.range e = (s : Set _) from s.range_orderEmbOfFin _]
    exact mem_back
  have hm (i y : Fin n) : M i y =
      if b i then (1 : Mat RF n n) (x i) y else A (x i) y := by
    unfold M
    rw [submatrix_apply,hx,stack_slot,id_eq]
  obtain ⟨σ,_,ht⟩ := complement_det M e.injective (fun i hi => by
    have hb : b i = true := by simpa only [he,Bool.not_eq_false] using hi
    exact ⟨x i,fun y => by rw [hm,ite_eq_left hb]⟩) hn
  have hu : M.submatrix e (σ ∘ e) = A.submatrix (x ∘ e) (σ ∘ e) := by
    apply Matrix.ext
    intro i j
    simp only [submatrix_apply,hm,(he (e i)).mp ⟨i,rfl⟩,Bool.false_eq_true,ite_false,
      Function.comp_apply]
  change RGrade k (w * M.det)
  apply RGrade.perm σ
  rw [mul_left_comm,ht,hu]
  exact h _ _ _

theorem ExtGrade.mul {r : ℕ} {Y : Mat RF m n} (h : ExtGrade k w Y)
    (D : Mat RF r m) (hD : ∀ i j, RGrade 1 (D i j)) :
    ExtGrade (k+n) w (D * Y) := by
  intro I
  rw [submatrix_mul _ _ I id id Function.bijective_id,submatrix_id_id,det_mul_expand_rows,
    Finset.mul_sum]
  apply RGrade.sum
  intro J _
  rw [mul_left_comm]
  have hp := RGrade.prod (s := univ) (b := fun _ : Fin n => 1)
    (u := fun i => D.submatrix I id i (J i)) (fun i _ => hD _ _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hp
  exact (hp.mul (h J)).mono (add_comm _ _).le

theorem graded_one (x y : Fin n) : RGrade 1 ((1 : Mat RF n n) x y) := by
  rw [Matrix.one_apply]
  split_ifs
  · exact RGrade.one.mono (by decide)
  exact RGrade.zero _

theorem AllMinors.shear (h : AllMinors k w A) (he : ∀ i j, RGrade 1 (E i j)) :
    ExtGrade (k+n) w (stack (1 : Mat RF n n) (A+E)) := by
  let D := stack (beside (1 : Mat RF n n) (0 : Mat RF n n)) (beside E (1 : Mat RF n n))
  have hd : ∀ i j, RGrade 1 (D i j) := by
    intro i j
    obtain ⟨b,x,rfl⟩ := slot_surj i
    obtain ⟨a,y,rfl⟩ := slot_surj j
    unfold D
    rw [stack_slot,beside_slot,beside_slot]
    cases b <;> cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact graded_one x y
    · exact he x y
    · exact RGrade.zero _
    exact graded_one x y
  have ht := h.augment.mul D hd
  simpa only [D,stack_mul,beside_mul_stack,Matrix.one_mul,Matrix.zero_mul,
    Matrix.mul_one,add_zero,add_comm E] using ht

end CriticalFeedback.Dilation
