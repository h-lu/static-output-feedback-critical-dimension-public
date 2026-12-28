module

public import Solution.ComplexBlocks

/-! # Nonnegative complex block determinants by paired elimination -/

public section
noncomputable section
open Matrix
namespace CriticalFeedback.Dilation

variable {n : ℕ}

theorem qblock_perm (A B : Mat ℂ n n) (σ : Equiv.Perm (Fin n)) :
    (qblock (A.submatrix σ id) (B.submatrix σ id)).det = (qblock A B).det := by
  have he : qblock (A.submatrix σ id) (B.submatrix σ id) =
      (qblock A B).submatrix (Equiv.Perm.sumCongr σ σ) id := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  rw [he,det_permute,Equiv.Perm.sign_sumCongr,Int.units_mul_self]
  simp

@[expose] def splitPair (n : ℕ) : Twice 1 ⊕ Twice n ≃ Twice (n+1) :=
  let σ : Fin 1 ⊕ Fin n ≃ Fin (n+1) := (Equiv.sumComm _ _).trans finSumFinEquiv
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr σ σ)

theorem qblock_split (A B : Mat ℂ (n+1) (n+1)) :
    let last := fun _ : Fin 1 => Fin.last n
    let front := Fin.castSucc (n := n)
    (qblock A B).submatrix (splitPair n) (splitPair n) =
      fromBlocks (qblock (A.submatrix last last) (B.submatrix last last))
        (qblock (A.submatrix last front) (B.submatrix last front))
        (qblock (A.submatrix front last) (B.submatrix front last))
        (qblock (A.submatrix front front) (B.submatrix front front)) := by
  intro last front
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [qblock,splitPair,Equiv.sumSumSumComm,last,front,show ∀ i : Fin 1, Fin.natAdd n i =
      Fin.last n from fun i => Fin.ext (by simp)]
  all_goals rfl

theorem eliminate_pair (A : TwinMat 1 1) (B : TwinMat 1 n) (C : TwinMat n 1)
    (D : TwinMat n n) {E : TwinMat 1 1} (h : E*A = 1) :
    (fromBlocks A B C D).det = A.det * (D-C*E*B).det := by
  let L := fromBlocks (1 : TwinMat 1 1) (0 : TwinMat 1 n) (-(C*E)) (1 : TwinMat n n)
  have he : L * fromBlocks A B C D = fromBlocks A B 0 (D-C*E*B) := by
    simp [L,fromBlocks_multiply,Matrix.mul_assoc C E A,h,neg_add_eq_sub]
  have ht : L.det = 1 := by simp [L]
  rw [← one_mul (fromBlocks A B C D).det,← ht,← Matrix.det_mul,he,det_fromBlocks_zero₂₁]

theorem qblock_nonneg (A B : Mat ℂ n n) :
    ∃ r : ℝ, 0 ≤ r ∧ (qblock A B).det = r := by
  induction n with
  | zero => exact ⟨1,zero_le_one,by simp⟩
  | succ n ih =>
    let j := Fin.last n
    by_cases hn : ∃ i, A i j ≠ 0 ∨ B i j ≠ 0
    · obtain ⟨i,hi⟩ := hn
      let σ := Equiv.swap j i
      let U := A.submatrix σ id
      let V := B.submatrix σ id
      let e := fun _ : Fin 1 => Fin.last n
      let f := Fin.castSucc (n := n)
      let X := U.submatrix e e
      let Y := V.submatrix e e
      have hp : X 0 0 ≠ 0 ∨ Y 0 0 ≠ 0 := by
        change A (Equiv.swap j i j) j ≠ 0 ∨ B (Equiv.swap j i j) j ≠ 0
        rwa [Equiv.swap_apply_left]
      obtain ⟨E,hE,hEA⟩ := qblock_inverse X Y hp
      obtain ⟨P,Q,hPQ⟩ := (qblock_is (U.submatrix f f) (V.submatrix f f)).sub
        (((qblock_is (U.submatrix f e) (V.submatrix f e)).mul hE).mul
          (qblock_is (U.submatrix e f) (V.submatrix e f)))
      obtain ⟨r,hr,hdet⟩ := ih P Q
      refine ⟨(Complex.normSq (X 0 0) + Complex.normSq (Y 0 0))*r,
        mul_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hr,?_⟩
      rw [← qblock_perm A B σ,← det_submatrix_equiv_self (splitPair n),qblock_split,
        eliminate_pair _ _ _ _ hEA,hPQ,qblock_det_one,hdet,Complex.ofReal_mul]
    push Not at hn
    refine ⟨0,le_rfl,?_⟩
    rw [Complex.ofReal_zero]
    apply det_eq_zero_of_column_eq_zero (.inl j)
    rintro (i|i)
    · exact (hn i).1
    · exact (hn i).2

end CriticalFeedback.Dilation
