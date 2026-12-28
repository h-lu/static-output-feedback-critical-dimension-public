module

public import Solution.ShiftObstruction

/-! # Complex blocks preserved by quaternionic elimination -/

public section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace CriticalFeedback.Dilation

abbrev Twice (m : ℕ) := Fin m ⊕ Fin m
abbrev TwinMat (m n : ℕ) := Matrix (Twice m) (Twice n) ℂ

variable {m n k : ℕ}

@[expose] def qblock (A B : Mat ℂ m n) : TwinMat m n :=
  fromBlocks A (-(B.map (starRingEnd ℂ))) B (A.map (starRingEnd ℂ))

@[expose] def IsQ (M : TwinMat m n) : Prop := ∃ A B, M = qblock A B

theorem qblock_is (A B : Mat ℂ m n) : IsQ (qblock A B) := ⟨A,B,rfl⟩

theorem conjugate_twice (A : Mat ℂ m n) : (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A :=
  Matrix.ext fun _ _ => Complex.conj_conj _

theorem IsQ.sub {A B : TwinMat m n} (h : IsQ A) (g : IsQ B) : IsQ (A-B) := by
  obtain ⟨X,Y,rfl⟩ := h
  obtain ⟨U,V,rfl⟩ := g
  refine ⟨X-U,Y-V,?_⟩
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [qblock,neg_sub]
  abel

theorem IsQ.mul {A : TwinMat m n} {B : TwinMat n k} (h : IsQ A) (g : IsQ B) : IsQ (A*B) := by
  obtain ⟨X,Y,rfl⟩ := h
  obtain ⟨U,V,rfl⟩ := g
  refine ⟨X * U - Y.map (starRingEnd ℂ) * V,Y * U + X.map (starRingEnd ℂ) * V,?_⟩
  unfold qblock
  rw [Matrix.map_sub _ (map_sub (starRingEnd ℂ))]
  simp only [fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_neg,Matrix.map_add _ (map_add _),
    Matrix.map_mul,conjugate_twice,neg_add,sub_eq_add_neg,add_comm]

theorem IsQ.real_smul {A : TwinMat m n} (h : IsQ A) (r : ℝ) : IsQ ((r:ℂ) • A) := by
  obtain ⟨X,Y,rfl⟩ := h
  exact ⟨(r:ℂ) • X,(r:ℂ) • Y,by simp only [qblock,fromBlocks_smul,map_scalar,
    Complex.conj_ofReal,smul_neg]⟩

theorem qblock_det_one (A B : Mat ℂ 1 1) :
    (qblock A B).det = ((Complex.normSq (A 0 0) + Complex.normSq (B 0 0) : ℝ):ℂ) := by
  rw [← det_submatrix_equiv_self finSumFinEquiv.symm]
  have he : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = .inl 0 :=
    finSumFinEquiv.symm_apply_apply (.inl 0)
  have hf : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = .inr 0 :=
    finSumFinEquiv.symm_apply_apply (.inr 0)
  rw [det_fin_two]
  simp only [qblock,submatrix_apply,he,hf,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.map_apply,
    Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
  ring

theorem qblock_conj_mul (A B : Mat ℂ 1 1) :
    qblock (A.map (starRingEnd ℂ)) (-B) * qblock A B =
      ((Complex.normSq (A 0 0) + Complex.normSq (B 0 0) : ℝ):ℂ) • (1 : TwinMat 1 1) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;>
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0] <;>
    simp [qblock,Matrix.mul_apply,
      Complex.normSq_eq_conj_mul_self] <;> ring

theorem qblock_inverse (A B : Mat ℂ 1 1) (h : A 0 0 ≠ 0 ∨ B 0 0 ≠ 0) :
    ∃ C : TwinMat 1 1, IsQ C ∧ C * qblock A B = 1 := by
  let r := Complex.normSq (A 0 0) + Complex.normSq (B 0 0)
  have hr : 0 < r := by
    rcases h with h|h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
  refine ⟨_,(qblock_is (A.map (starRingEnd ℂ)) (-B)).real_smul r⁻¹,?_⟩
  rw [Matrix.smul_mul,qblock_conj_mul,smul_smul,← Complex.ofReal_mul,
    inv_mul_cancel₀ hr.ne',Complex.ofReal_one,one_smul]

end CriticalFeedback.Dilation
