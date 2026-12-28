module

public import Solution.PrimitiveRow

/-! # Removal of common factors at the finite points and at infinity -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a b g : ℕ} {P U : Row} {lam : ℝ} {c w : RPoly} {l : Leading} {e : Grades}

theorem reduced_cross (hp : rowBound b P) (hu : rowBound g U)
    (hv : V lam P = scaleV c U) (i : Fin 3) :
    W lam P * moveRow lam P i = c * dilate lam c * (C lam * V lam U i) := by
  have h := v_cross hp lam i
  rw [hv,move_scaleV,cross_scaled,← (v_bounds hu lam i).1] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  linear_combination -h

theorem reduced_W (hp : rowBound b P) (hu : rowBound g U) (hprim : Primitive P)
    (hv : V lam P = scaleV c U) : c * dilate lam c ∣ W lam P := by
  obtain ⟨R,hR⟩ := bezout_row hprim
  have h : dot (moveRow lam P) (moveRow lam R) = 1 := by
    change dot (dilHom lam ∘ P) (dilHom lam ∘ R) = 1
    rw [← map_dot,hR,map_one]
  rw [← mul_one (W lam P),← h,dot,mul_sum]
  exact dvd_sum fun i _ => by
    rw [← mul_assoc,reduced_cross hp hu hv]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem reduced_W_degree (hl : lam ≠ 0) (he : l.ok a) (hu : rowBound (2*l.b-2-g) U)
    (hc : c ≠ 0) (hv : V lam l.P = scaleV c U)
    (hw : W lam l.P = c * dilate lam c * w) (hn : w ≠ 0) :
    w.natDegree + 2*g ≤ 3*l.b-6 := by
  obtain ⟨i,hi⟩ := he.2.2.2.1
  have ht := reduced_cross he.P_bound hu hv i
  rw [hw,mul_assoc] at ht
  have ht := mul_left_cancel₀ (mul_ne_zero hc (dil_ne hl hc)) ht
  have hd := congrArg natDegree ht
  change (w * dilate lam (l.P i)).natDegree = _ at hd
  rw [natDegree_mul hn (dil_ne hl (triple_entry he.triple i)),natDegree_C_mul hl] at hd
  change w.natDegree + (dilate lam (l.P i)).natDegree = _ at hd
  rw [dil_degree_eq hl,hi] at hd
  have := (v_bounds hu lam i).2
  have := he.1
  omega

theorem common_dots (hl : lam ≠ 0) (hp : rowBound b P) (h : common lam P e c U w) :
    dot U (moveRow (lam^2) P) = X^2 * dilate lam c * w ∧
    C lam * dot (moveRow lam U) P = X^2 * c * w := by
  obtain ⟨hc,_,_,_,_,hv,hw,_⟩ := h
  have he : cross P (moveRow lam P) = scaleV X (scaleV c U) :=
    (show cross P (moveRow lam P) = scaleV X (V lam P) from
      funext fun j => (v_bounds hp lam j).1.symm).trans (by rw [hv];rfl)
  have ht := (w_bounds hp lam).1
  rw [hw] at ht
  constructor
  · rw [he,dot_scaleV,dot_scaleV] at ht
    apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℝ)) hc)
    linear_combination -ht
  have hm : cross (moveRow lam P) (moveRow (lam^2) P) =
      scaleV (C lam*X) (scaleV (dilate lam c) (moveRow lam U)) := by
    rw [sq,← move_mul,← cross_move,he,move_scaleV,move_scaleV]
    change scaleV (dilHom lam X) _ = _
    rw [dilHom_X]
  rw [← dot_cross,hm,dot_symm,dot_scaleV,dot_scaleV] at ht
  apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℝ)) (dil_ne hl hc))
  linear_combination -ht

theorem commonFactors : CommonFactors := by
  intro a lam l ha he hl hq
  obtain ⟨_,_,hv,hw,hb,_⟩ := pairLimit a lam l ha hl hq he
  obtain ⟨U,c,hc,hp,hV⟩ := primitive_factor hv
  obtain ⟨g,hg,hu,i,hi⟩ := quotient_row_degree hv hb hc hV
  obtain ⟨w,hW⟩ := reduced_W he.P_bound hu he.primitive hV
  have hn := right_ne_zero_of_mul (hW.symm.trans_ne hw)
  have hj := reduced_W_degree hl.ne he hu hc hV hW hn
  let e : Grades := ⟨l.b,l.ℓ,g,3*l.b-6-2*g⟩
  have h : common lam l.P e c U w :=
    ⟨hc,hg,hp,hu,⟨i,hi⟩,hV,hW,hn,Nat.le_sub_of_add_le hj⟩
  exact ⟨e,c,U,w,⟨he.1,he.2.1,Nat.sub_add_cancel (by omega)⟩,rfl,rfl,h,
    common_dots hl.ne he.P_bound h⟩

end CriticalFeedback.Reflection
