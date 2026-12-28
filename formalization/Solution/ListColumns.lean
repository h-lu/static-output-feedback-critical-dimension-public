module

public import Solution.DilationBasics

/-! # The two coefficient blocks in arbitrary translated coordinates -/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Dilation
variable {d : Size} {m n : ℕ}

theorem grade_nat {f : RPoly} {n : ℕ} : grade n f ↔ f.natDegree ≤ n := by
  unfold grade
  constructor
  · rintro (rfl|h)
    · simp
    · omega
  exact fun h => Or.inr (by omega)

theorem gradeV_nat {F : Vec m} {n : ℕ} : gradeV n F ↔ ∀ j, (F j).natDegree ≤ n :=
  forall_congr' fun _ => grade_nat

theorem col_degree (Y : Mat ℝ (n+1) m) (j : Fin m) : (column Y j).natDegree ≤ n :=
  Nat.le_of_lt_succ (column_degree _ _ (by omega))

theorem translate_degree (f : RPoly) (c : ℝ) : (f.comp (X-C c)).natDegree = f.natDegree := by
  rw [natDegree_comp,natDegree_X_sub_C,mul_one]

theorem translate_back (f : RPoly) (c : ℝ) : (f.comp (X-C c)).comp (X-C (-c)) = f := by
  rw [comp_assoc,sub_comp,X_comp,C_comp,map_neg,sub_neg_eq_add,add_sub_cancel_right,comp_X]

theorem translated_injective (c : ℝ) : Function.Injective (fun f : RPoly => f.comp (X-C c)) :=
  Function.LeftInverse.injective (g := fun f : RPoly => f.comp (X-C (-c))) (fun f => translate_back f _)

theorem col_coefficients (F : Vec m) (hf : gradeV n F) (j : Fin m) :
    column (coefficients n F) j = F j :=
  column_coefficients _ _ _ (Nat.lt_succ_of_le (gradeV_nat.mp hf _)) fun _ => rfl

theorem col_inj {A B : Mat ℝ n m} (h : ∀ j, column A j = column B j) : A = B := by
  ext i j
  rw [← coeff_column A j i,← coeff_column B j i,h]

@[expose] def coordSplit (h : d.valid) :
    Fin (d.D+1) ⊕ Fin (d.dG+1) ≃ Fin (d.m+d.p) :=
  finSumFinEquiv.trans (finCongr (dimensions d h).2.1)

theorem split_left (h : d.valid) (i : Fin (d.D+1)) :
    (coordSplit h (.inl i)).val = i.val := rfl
theorem split_right (h : d.valid) (i : Fin (d.dG+1)) :
    (coordSplit h (.inr i)).val = d.D+1+i.val := rfl

@[expose] def firstRows (h : d.valid) (Y : BasisMat ℝ d.m d.p) : Mat ℝ (d.D+1) d.m :=
  Y.submatrix (coordSplit h ∘ Sum.inl) id
@[expose] def secondRows (h : d.valid) (Y : BasisMat ℝ d.m d.p) : Mat ℝ (d.dG+1) d.m :=
  Y.submatrix (coordSplit h ∘ Sum.inr) id

theorem col_translate (Y : Mat ℝ n m) (j : Fin m) (c : ℝ) :
    (column Y j).comp (X-C c) = ∑ i, C (Y i j) * (X-C c)^i.val := by
  change (compRingHom (X-C c)) (∑ i, monomial i.val (Y i j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (monomial i.val (Y i j)).comp _ = _
  rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]

theorem from_F (h : d.valid) (c : ℝ) (Y : BasisMat ℝ d.m d.p) (j : Fin d.m) :
    (fromColumns d c Y).F j = (column (firstRows h Y) j).comp (X-C c) := by
  rw [col_translate,fromColumns]
  dsimp only
  erw [← (coordSplit h).sum_comp,Fintype.sum_sum_type]
  simp [split_left,split_right,firstRows,show ∀ i : Fin (d.D+1), i.val ≤ d.D from
    fun i => Nat.le_of_lt_succ i.isLt,show ∀ i : Fin (d.dG+1), ¬ d.D+1+i.val ≤ d.D from
    fun _ => by omega]

theorem from_G (h : d.valid) (c : ℝ) (Y : BasisMat ℝ d.m d.p) (j : Fin d.m) :
    (fromColumns d c Y).G j = (column (secondRows h Y) j).comp (X-C c) := by
  rw [col_translate,fromColumns]
  dsimp only
  erw [← (coordSplit h).sum_comp,Fintype.sum_sum_type]
  simp [split_left,split_right,secondRows,show ∀ i : Fin (d.D+1), ¬ d.D < i.val from
    fun i => by omega,show ∀ i : Fin (d.dG+1), d.D < d.D+1+i.val from fun _ => by omega]

theorem size_inj (h : d.valid) (c : ℝ) : Function.Injective (fromColumns d c) := by
  intro A B he
  have h₁ : firstRows h A = firstRows h B := by
    apply col_inj
    intro j
    apply translated_injective c
    simpa only [from_F h] using congrArg (fun H => H.F j) he
  have h₂ : secondRows h A = secondRows h B := by
    apply col_inj
    intro j
    apply translated_injective c
    simpa only [from_G h] using congrArg (fun H => H.G j) he
  ext i j
  obtain ⟨i,rfl⟩ := (coordSplit h).surjective i
  cases i with
  | inl i => exact congrFun (congrFun h₁ i) j
  | inr i => exact congrFun (congrFun h₂ i) j

theorem input_exists (h : d.valid) (c : ℝ) (H : Generators d.m)
    (hf : gradeV d.D H.F) (hg : gradeV d.dG H.G) :
    ∃! Y, fromColumns d c Y = H := by
  let F := fun j => (H.F j).comp (X-C (-c))
  let G := fun j => (H.G j).comp (X-C (-c))
  let A := coefficients d.D F
  let B := coefficients d.dG G
  let Y : BasisMat ℝ d.m d.p := (Matrix.fromRows A B).submatrix (coordSplit h).symm id
  have ha : firstRows h Y = A := by ext i j; simp [firstRows,Y]
  have hb : secondRows h Y = B := by ext i j; simp [secondRows,Y]
  have hf' : gradeV d.D F := gradeV_nat.mpr fun j => by
    rw [show F j = _ from rfl,translate_degree]
    exact gradeV_nat.mp hf j
  have hg' : gradeV d.dG G := gradeV_nat.mpr fun j => by
    rw [show G j = _ from rfl,translate_degree]
    exact gradeV_nat.mp hg j
  suffices he : fromColumns d c Y = H from ⟨Y,he,fun Z hz => size_inj h c (hz.trans he.symm)⟩
  have back (f : RPoly) : (f.comp (X-C (-c))).comp (X-C c) = f := by
    simpa using translate_back f (-c)
  have hF : (fromColumns d c Y).F = H.F := by
    funext j
    rw [from_F h,ha,show A = _ from rfl,col_coefficients F hf']
    exact back _
  have hG : (fromColumns d c Y).G = H.G := by
    funext j
    rw [from_G h,hb,show B = _ from rfl,col_coefficients G hg']
    exact back _
  exact (show ∀ X Y : Generators d.m, X.F = Y.F → X.G = Y.G → X = Y by
    rintro ⟨x,y⟩ ⟨x',y'⟩ hx hy; exact congrArg₂ Generators.mk hx hy) _ _ hF hG

end CriticalFeedback.Dilation

