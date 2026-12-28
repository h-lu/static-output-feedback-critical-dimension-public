module

public import Solution.MatrixSpecialize

/-! # A deleted row and column can cost at most one kernel dimension -/

public section
noncomputable section
open Matrix Module Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {s : ℕ}

theorem deleted_kernel {P : Mat ℂ (s+1) (s+1)} {W : Mat ℂ s s}
    (hp : P.det ≠ 0) (hc : P.submatrix Fin.succ Fin.succ = -W) :
    finrank ℂ (LinearMap.ker W.toLin') ≤ 1 := by
  let K := LinearMap.ker W.toLin'
  let R : Mat ℂ 1 s := Matrix.of fun _ j => P 0 j.succ
  let f := R.toLin'.comp K.subtype
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    have hz : W *ᵥ v.val = 0 := v.property
    have hv' : R *ᵥ v.val = 0 := hv
    let u : Fin (s+1) → ℂ := Fin.cons 0 v.val
    have hu : P *ᵥ u = 0 := by
      funext i
      rw [mulVec,dotProduct,Fin.sum_univ_succ]
      simp only [u,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
      cases i using Fin.cases with
      | zero => exact congrFun hv' 0
      | succ i =>
        change (P.submatrix Fin.succ Fin.succ *ᵥ v.val) i = 0
        rw [hc,neg_mulVec,hz,neg_zero];rfl
    have he : u = 0 := frame_iff_injective.mp (frame_iff_det.mpr hp)
      (hu.trans (mulVec_zero P).symm)
    apply Subtype.ext
    funext i
    change v.val i = 0
    simpa only [u,Fin.cons_succ,Pi.zero_apply] using congrFun he i.succ
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at h
  exact h

theorem deleted_regular {P : Mat ℂ (s+1) (s+1)} (hp : P.det ≠ 0)
    {A : Mat ℂ s s} (hc : P.submatrix Fin.succ Fin.succ = -(1 + A.map star * A)) :
    (P.submatrix Fin.succ Fin.succ).det ≠ 0 := by
  have h := deleted_kernel hp hc
  obtain ⟨k,hk⟩ := nullity_even A
  have hu := ker_dim (1 + A.map star * A)
  have hn : (1 + A.map star * A).det ≠ 0 :=
    frame_iff_det.mp (show (1 + A.map star * A).rank = s by omega)
  rw [hc,det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn

theorem sharp_flip (s : ℕ) (G : Graph) :
    sharpA s (-1) 0 G = (shortA s (-1) 0 G).map flipHom := by
  have he : embed (φ (-1) 0 1) = -t := by simp [φ,t]
  rw [sharpA,reflect_twist,he,add_neg_cancel,zero_smul,sub_zero]

theorem norm_corner_regular {y : ℝ} {G : Graph} {M : Mat ℂ (s+1) (s+1)}
    (h : MatSpec (axisHom y) (bigH (s+1) (-1) 0 G) M)
    (hn : (M^2 + axisHom y X • M - 1).det ≠ 0) :
    ((M^2 + axisHom y X • M - 1).submatrix Fin.succ Fin.succ).det ≠ 0 := by
  have ht := (h.add ((MatSpec.one _).smul (SpecVal.poly (axisHom y) X))).submat
    Fin.castSucc Fin.succ
  have he : (bigH (s+1) (-1) 0 G + t • (1 : Mat RF _ _)).submatrix Fin.castSucc Fin.succ =
      shortA s (-1) 0 G := Matrix.ext fun i j => H_right _ _ _ i j
  rw [← show t = embed X from rfl,he] at ht
  apply deleted_regular hn
  apply (h.norm.submat Fin.succ Fin.succ).same (((MatSpec.one _).add (ht.flip.mul ht)).neg)
  change lowerCorner (normMat _) = _
  rw [normMat,corner_product _ _ (by norm_num : (-1:ℝ) ≠ 0),sharp_flip]

end CriticalFeedback.Dilation
