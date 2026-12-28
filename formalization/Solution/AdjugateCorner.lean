module

public import Solution.DoubleCover

/-! # A denominator-free cofactor identity

The adjugate product identity applies in a commutative ring, including
when both matrices are singular.
-/

public section
noncomputable section
open Matrix
namespace CriticalFeedback.Dilation
open Bridge

variable {n s : ℕ}

theorem adjugate_difference {R : Type} [CommRing R] (A B : Mat R n n) {u : R}
    (h : B - A = u • (1 : Mat R n n)) :
    u • adjugate (B * A) = B.det • adjugate A - A.det • adjugate B := by
  calc
    _ = adjugate A * (B-A) * adjugate B := by
      rw [h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,adjugate_mul_distrib]
    _ = _ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,adjugate_mul,Matrix.mul_assoc,mul_adjugate,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem adjugate_corner (A : Mat RF (s+1) (s+1)) : adjugate A 0 0 = (lowerCorner A).det := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp [lowerCorner]

theorem det_corner_difference (A B : Mat RF (s+1) (s+1)) {u : RF}
    (h : B-A = u • (1 : Mat RF (s+1) (s+1))) :
    (lowerCorner A).det * B.det - (lowerCorner B).det * A.det =
      u * (lowerCorner (B * A)).det := by
  have he := congrFun (congrFun (adjugate_difference A B h) 0) 0
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,adjugate_corner] at he
  rw [he,mul_comm _ B.det,mul_comm _ A.det]

@[expose] def liftMat (H : Mat RF n n) : Mat RF n n := t • 1 + H.map coverHom

theorem det_lift (H : Mat RF n n) : liftedDet H = (liftMat H).det := by
  rw [liftedDet,subst_cover];rfl

theorem map_scalar {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (g : R →+* S) (a : R) (A : Mat R n m) :
    (a • A).map g = g a • A.map g := by
  apply Matrix.ext
  intro i j
  exact map_mul g a (A i j)

theorem lift_corner (H : Mat RF (s+1) (s+1)) :
    lowerCorner (liftMat H) = liftMat (lowerCorner H) := by
  apply Matrix.ext
  intro i j
  simp [lowerCorner,liftMat,Matrix.one_apply]

theorem swap_lift (H : Mat RF n n) :
    (liftMat H).map swapHom = swapHom t • 1 + H.map coverHom := by
  rw [liftMat,Matrix.map_add _ (map_add _),map_scalar,Matrix.map_one _ (map_zero _) (map_one _)]
  congr 1
  exact Matrix.ext fun _ _ => swap_fixed _

theorem lift_product (H : Mat RF n n) :
    (liftMat H).map swapHom * liftMat H = (H^2 + t • H - 1).map coverHom := by
  rw [swap_lift,liftMat,Matrix.map_sub _ (map_sub _),Matrix.map_add _ (map_add _),
    map_scalar,cover_t,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_pow,sq,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,mul_comm (swapHom t),norm_t,neg_one_smul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,← trace_t,add_smul]
  abel

theorem corner_cross (H : Mat RF (s+1) (s+1)) {a b c d : RF}
    (hz : liftedDet (lowerCorner H) = pairValue a b) (hd : liftedDet H = pairValue c d) :
    a*d-b*c = (lowerCorner (H^2 + t • H - 1)).det := by
  have he : (liftMat H).map swapHom - liftMat H = (swapHom t-t) • (1 : Mat RF _ _) := by
    rw [swap_lift,liftMat,add_sub_add_right_eq_sub,sub_smul]
  have ht := det_corner_difference _ _ he
  have hl (A : Mat RF (s+1) (s+1)) (g : RF →+* RF) :
      (lowerCorner (A.map g)).det = g (lowerCorner A).det :=
    det_map_ring _ _
  rw [hl,det_map_ring,lift_product,hl,lift_corner,← det_lift,← det_lift,hz,hd,
    pair_cross] at ht
  exact coverHom.injective (mul_left_cancel₀ (sub_ne_zero.mpr (sub_ne_zero.mp diff_ne).symm) ht)

end CriticalFeedback.Dilation
