module

public import Solution.ExteriorProduct

/-! # Uniform polynomial grades of the short graph and its cofactor -/

public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {l : Block} {s : ℕ} {G : Graph} {q c : ℝ}

theorem sum_indices_lo {j n : ℕ} {I : Fin j → Fin n} (h : StrictMono I) :
    (j.choose 2 : ℤ) ≤ ∑ i, ((I i).val:ℤ) := by
  have ht := (lower_indices univ (fun i => (I i).val)
    (Fin.val_injective.comp h.injective).injOn).1
  rw [card_univ,Fintype.card_fin] at ht
  rw [← Nat.cast_sum]
  exact Int.ofNat_le.mpr ht

theorem minorGrade.all (h : minorGrade d l q c G) (hd : d.valid) :
    AllMinors d.L (embed G.w) (hankel l.r G.b q c) := by
  intro j I J
  apply RGrade.sort_minor
  intro hi hj
  obtain ⟨f,hf,he⟩ := h j _ _ hi hj
  exact ⟨f,hf.mono (grade_le_L hd (by linarith [sum_indices_lo hi,sum_indices_lo hj,choose2_cast j])),he⟩

@[expose] def shortCore (s : ℕ) (q c : ℝ) (G : Graph) :=
  diagSign s * hankel s (fun j => G.b (j+1)) q c

theorem minorGrade.short (h : minorGrade d l q c G) (hd : d.valid) (hl : l.r = s+1) :
    AllMinors d.L (embed G.w) (shortCore s q c G) := by
  have ht := h.all hd
  rw [hl] at ht
  have he : hankel s (fun j => G.b (j+1)) q c =
      (hankel (s+1) G.b q c).submatrix Fin.castSucc Fin.succ := by
    apply Matrix.ext
    intro i j
    simp [hankel,anti,← add_assoc]
  unfold shortCore
  rw [he]
  apply AllMinors.diag
  exact fun j I J => ht j (Fin.castSucc ∘ I) (Fin.succ ∘ J)

theorem odd_grade (i j : Fin s) :
    RGrade 1 ((t • subdiags s 1) i j) := by
  rw [Matrix.smul_apply,smul_eq_mul,subdiags,of_apply]
  split_ifs
  · rw [mul_one];exact RGrade.var
  rw [mul_zero];exact RGrade.zero _

theorem sharp_eq (hq : q ≠ 0) (c : ℝ) (G : Graph) (s : ℕ) :
    sharpA s q c G = (shortCore s q c G).map (twist q c 1) + -(t • subdiags s 1) := by
  have he : (subdiags s 1).map (twisted hq c 1) = subdiags s 1 := by
    apply Matrix.ext
    intro i j
    simp [subdiags,apply_ite (twisted hq c 1)]
  have ht : twisted hq c 1 t = embed (φ q c 1) := by rw [t,twisted_embed,X_comp]
  rw [sharpA,shortA,twist_eq hq,Matrix.map_add _ (map_add _),map_scalar,he,ht,add_smul,
    add_sub_add_right_eq_sub,sub_eq_add_neg]
  rfl

theorem short_ext (hd : d.valid) (hl : l.r = s+1) (h : minorGrade d l q c G) :
    ExtGrade (d.L+s : ℕ) (embed G.w) (omegaGraph s q c G) := by
  rw [Nat.cast_add]
  exact (h.short hd hl).shear odd_grade

theorem sharp_ext (hd : d.valid) (hl : l.r = s+1) (h : minorGrade d l q c G) (hq : q ≠ 0) :
    ExtGrade (d.L+s : ℕ) (twist q c 1 (embed G.w))
      (beside (1 : Mat RF s s) (sharpA s q c G))ᵀ := by
  rw [Nat.cast_add,transpose_beside,transpose_one,sharp_eq hq,transpose_add,transpose_neg]
  exact ((h.short hd hl).twist hq c 1).transpose.shear (fun i j => (odd_grade j i).neg)

theorem cofactorGrades : CofactorGrades := by
  intro d l s hd hl _ q c G hq hg
  have ht := short_ext hd hl hg.2.2.2.1
  refine ⟨ht.exists_rep hg.2.1 (frame_stack _),RGrade.iff.mp ?_⟩
  have he := (sharp_ext hd hl hg.2.2.2.1 hq.1.ne).pair ht
  rw [omegaGraph,beside_mul_stack,Matrix.one_mul,mul_comm (twist _ _ _ _),
    ← two_mul,← Nat.cast_ofNat (R := ℤ),← Nat.cast_mul] at he
  exact he

end CriticalFeedback.Dilation
