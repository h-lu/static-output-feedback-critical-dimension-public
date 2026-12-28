module

public import Solution.MarkBalance

/-! # Weighted minor bounds for the full and deleted determinants -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
open Bridge
variable {n j u δ : ℕ} {d : Size} {l : Block} {q c : ℝ} {G : Graph} {M : Mat RF n n}

theorem minorGrade.unsorted (h : minorGrade d l q c G) (I J : Fin j → Fin l.r) :
    RGrade (gradeBound d (l.i+j-(d.a:ℤ))
      ((∑ i, ((I i).val:ℤ)) + (∑ i, ((J i).val:ℤ)) - (j:ℤ)*(j-1:ℤ)))
      (embed G.w * ((hankel l.r G.b q c).submatrix I J).det) := by
  apply RGrade.sort_minor
  intro hi hj
  have ht := h j _ _ hi hj
  simp only [Function.comp_apply,Equiv.sum_comp (Tuple.sort I) (fun i => ((I i).val:ℤ)),
    Equiv.sum_comp (Tuple.sort J) (fun i => ((J i).val:ℤ))] at ht
  exact ht

@[expose] def SignedWindow (l : Block) (q c : ℝ) (G : Graph) (δ : ℕ) (M : Mat RF n n) : Prop :=
  n ≤ l.r ∧ ∀ i k, M i k = sg (i.val+δ) * twist q c δ
    (anti l.r G.b q c i.val (k.val + 2*δ))

theorem full_window (hq : q ≠ 0) (l : Block) (c : ℝ) (G : Graph) :
    SignedWindow l q c G 0 (diagSign l.r * hankel l.r G.b q c) := by
  refine ⟨le_rfl,fun i k => ?_⟩
  simp [diagSign,diagonal_mul,hankel,sg,twist_zero hq]

theorem corner_window (hq : q ≠ 0) (hl : l.r = n+1) (c : ℝ) (G : Graph) :
    SignedWindow l q c G 1 (lowerCorner (diagSign (n+1) * hankel (n+1) G.b q c)) := by
  refine ⟨by omega,fun i k => ?_⟩
  simp [lowerCorner,diagSign,diagonal_mul,hankel,sg,hl,anti_step hq]

theorem SignedWindow.grade (hm : SignedWindow l q c G δ M) (hq : q ≠ 0)
    (hg : minorGrade d l q c G) (j u : ℕ) :
    RGrade (gradeBound d ((l.i:ℤ)+j-d.a) (2*(δ:ℤ)*j + 2*u))
      (twist q c δ (embed G.w) * Marks.grouped M j u) := by
  apply Marks.reduce
  intro I J hi hb
  by_cases hz : ∀ i, (J i).val + 2*δ < l.r
  · let A : Fin j → Fin l.r := fun i => ⟨(I i).val,lt_of_lt_of_le (I i).isLt hm.1⟩
    let B : Fin j → Fin l.r := fun i => ⟨(J i).val + 2*δ,hz i⟩
    have h := (hg.unsorted A B).twisted_grade hq c δ
    let T := ((hankel l.r G.b q c).submatrix A B).map (twisted hq c δ)
    have he : M.submatrix I J = Matrix.of fun i k => sg ((I i).val + δ) * T i k := by
      apply Matrix.ext
      intro i k
      rw [submatrix_apply,hm.2,twist_eq hq]
      rfl
    rw [he,det_mul_column,mul_left_comm,twist_eq hq]
    simp only [sg,← map_prod]
    rw [map_mul,← det_map_ring] at h
    apply RGrade.scale
    refine h.mono ?_
    simp only [A,B,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,gradeBound]
    linarith [sum_indices_lo hi,choose2_cast j]
  push Not at hz
  obtain ⟨i,hi'⟩ := hz
  have he : (M.submatrix I J).det = 0 := by
    apply det_eq_zero_of_column_eq_zero i
    intro k
    rw [submatrix_apply,hm.2,anti,ite_eq_right (by omega),twist_eq hq,map_zero,mul_zero]
  rw [he,mul_zero]
  exact RGrade.zero _

theorem SignedWindow.weighted (hm : SignedWindow l q c G δ M) (hq : q ≠ 0)
    (hg : minorGrade d l q c G) (j u : ℕ) :
    RGrade (gradeBound d ((l.i:ℤ)+j-d.a) (2*(δ:ℤ)*j + u))
      (twist q c δ (embed G.w) * t^u * Marks.grouped M j u) := by
  rw [mul_right_comm _ (t^u)]
  refine ((hm.grade hq hg j u).mul (RGrade.var.pow u)).mono ?_
  unfold gradeBound
  linarith

end CriticalFeedback.Dilation
