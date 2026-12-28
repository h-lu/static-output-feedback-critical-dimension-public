module

public import Solution.AdjugateCorner

/-! # The two factors of the deleted product -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {s : ℕ} {q : ℝ} (c : ℝ) (G : Graph)

theorem H_apply (n : ℕ) (q c : ℝ) (G : Graph) (i j : Fin n) :
    bigH n q c G i j =
      sg i.val * anti n G.b q c i.val j.val +
      if j.val < i.val ∧ (i.val-j.val)%2 = 0 then t else 0 := by
  simp [bigH,diagSign,diagonal_mul,hankel,sg,subdiags,mul_ite]

theorem short_apply (n : ℕ) (q c : ℝ) (G : Graph) (i j : Fin n) :
    shortA n q c G i j =
      sg i.val * anti n (fun k => G.b (k+1)) q c i.val j.val +
      if j.val < i.val ∧ (i.val-j.val)%2 = 1 then t else 0 := by
  simp [shortA,diagSign,diagonal_mul,hankel,sg,subdiags,mul_ite]

theorem sg_succ (i : ℕ) : sg (i+1) = -sg i := by
  rw [sg_mul,show sg 1 = -1 by simp [sg,sign],mul_neg,mul_one]

theorem H_last (q : ℝ) (i : Fin s) : bigH (s+1) q c G i.succ (Fin.last s) = 0 := by
  rw [H_apply,anti]
  simp only [Fin.val_succ,Fin.val_last]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero]

theorem H_right (q : ℝ) (i j : Fin s) :
    (bigH (s+1) q c G + t • (1 : Mat RF (s+1) (s+1))) i.castSucc j.succ = shortA s q c G i j := by
  rw [Matrix.add_apply,H_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,short_apply]
  simp only [Fin.val_succ,Fin.val_castSucc,anti,← add_assoc]
  have he : i.castSucc = j.succ ↔ i.val = j.val+1 := Fin.ext_iff
  simp only [he]
  split_ifs <;> first | omega | simp

theorem H_left (hq : q ≠ 0) (i j : Fin s) :
    bigH (s+1) q c G i.succ j.castSucc = -sharpA s q c G i j := by
  rw [H_apply,sharpA,Matrix.sub_apply,Matrix.map_apply,short_apply,Matrix.smul_apply,
    smul_eq_mul,subdiags,of_apply]
  have he : anti (s+1) G.b q c (i.val+1) j.val =
      twist q c 1 (anti s (fun k => G.b (k+1)) q c i.val j.val) := by
    rw [anti_step hq,anti,anti,← add_assoc]
    simp
  simp only [Fin.val_succ,Fin.val_castSucc,sg_succ,he,twist_eq hq,map_add,map_mul]
  have ht : twisted hq c 1 t = embed (φ q c 1) := by rw [t,twisted_embed,X_comp]
  have hs : twisted hq c 1 (sg i.val) = sg i.val := by rw [← twist_eq,sg,twist_real hq]
  rw [hs]
  split_ifs <;> first | omega | rw [ht];ring | rw [map_zero];ring

theorem corner_product (hq : q ≠ 0) (s : ℕ) :
    let H := bigH (s+1) q c G
    lowerCorner (H^2 + t • H - 1) = -(1 + sharpA s q c G * shortA s q c G) := by
  intro H
  have hu : H^2 + t • H = H * (H + t • (1 : Mat RF _ _)) := by
    rw [sq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
  rw [hu]
  apply Matrix.ext
  intro i j
  rw [lowerCorner,submatrix_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_castSucc,
    Matrix.neg_apply,Matrix.add_apply (A := (1 : Mat RF s s)),Matrix.mul_apply]
  simp only [H,H_last,zero_mul,add_zero,H_left c G hq,H_right,neg_mul,Finset.sum_neg_distrib,
    Matrix.one_apply,Fin.succ_inj]
  abel

theorem cofactor : Cofactor := by
  intro s q c G hq H z₀ z₁ d₀ d₁ hz hd
  have he := corner_cross H hz hd
  refine ⟨he,he.trans ?_⟩
  unfold H
  rw [corner_product c G hq.1.ne,det_neg,Fintype.card_fin,sign,map_pow,map_neg,map_one]

end CriticalFeedback.Dilation
