module

public import Solution.GraphRead

/-! # The middle determinant of the response -/

public section
noncomputable section
open Matrix
namespace CriticalFeedback.Dilation
open Bridge
variable {d : Size} {l : Block} (q c : ℝ) (G : Graph)

theorem arranged_early (x : Fin d.m) (hx : x.val < l.i) (y : Fin d.m) :
    arranged d l q c G x y = (1 : Mat RF d.m d.m) x y := by
  rw [arranged_apply,graph_top,Matrix.one_apply,
    ite_eq_right (show ¬(l.i ≤ y.val ∧ y.val = x.val) by omega),
    ite_eq_right (show ¬(l.i ≤ y.val ∧ y.val < x.val ∧ (x.val-y.val)%2 = 0) by omega),
    add_zero,add_zero,orient,ite_eq_left hx,map_one,one_mul]
  simp only [revFrom_val]
  split_ifs <;> first | exact map_one _ | exact map_zero _ | omega

theorem arranged_late (hl : l.ok d) (x y : Fin d.m) (hy : l.i+l.r ≤ y.val) :
    arranged d l q c G x y =
      (if y = x then t else 0) + (if y.val < x.val ∧ (x.val-y.val)%2 = 0 then cover else 0) := by
  have hm := hl
  unfold Block.ok at hm
  have hb : l.i ≤ (revFrom l.i y).val ∧ (revFrom l.i y).val < l.i+l.k := by
    rw [revFrom_val,ite_eq_right (by omega)]
    omega
  rw [arranged_apply,graph_top,ite_eq_right (not_lt.mpr hb.1),
    ite_eq_right (fun h => hb.2.not_ge h.1),map_zero,mul_zero,zero_add]
  simp [show l.i ≤ y.val by omega,Fin.ext_iff]

theorem arranged_mid (hl : l.ok d) (x y : Fin l.r) :
    let f := window (show l.i+l.r ≤ d.m by unfold Block.ok at hl;omega)
    arranged d l q c G (f x) (f y) =
      (t • (1 : Mat RF l.r l.r) + (bigH l.r q c G).map (Bridge.subst cover)) x y := by
  intro f
  have hm := hl
  unfold Block.ok at hm
  have hx : (f x).val = l.i+x.val := rfl
  have hy : (f y).val = l.i+y.val := rfl
  have ht : (revFrom l.i (f y)).val = d.m-1-y.val := by
    rw [revFrom_val,hy,ite_eq_right (by omega)]
    omega
  have he : l.i+l.k ≤ (revFrom l.i (f y)).val := by omega
  rw [arranged_apply,graph_top,ite_eq_right (by omega),ite_eq_left (by dsimp;omega)]
  simp only [Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    bigH,diagSign,diagonal_mul,hankel,of_apply,subdiags,subst_cover,map_add,map_mul,cover_real,
    cover_t,orient,hx,hy,ht]
  rw [show d.m-1-(d.m-1-y.val) = y.val by omega,ite_eq_right (show ¬ l.i+x.val < l.i by omega),
    Nat.add_sub_cancel_left,sg,cover_real,sign_mul,map_mul,← mul_assoc,mul_right_comm _ _ (algebraMap ℝ RF (sign l.i)),
    ← map_mul,sign_sq,map_one,one_mul]
  have hb : (l.i+x.val-(l.i+y.val)) = x.val-y.val := by omega
  rw [hb]
  split_ifs <;> first | omega | simp only [map_zero,map_one,mul_one,mul_zero];ring

theorem arranged_value (hl : l.ok d) :
    (arranged d l q c G).det = liftedDet (bigH l.r q c G) * t^l.k := by
  have hm : l.i+l.r+l.k = d.m := by unfold Block.ok at hl;omega
  rw [det_window _ t hm (fun _ hx => arranged_early _ _ _ _ hx)]
  · exact congrArg (· * t^l.k) (congrArg Matrix.det (Matrix.ext (arranged_mid q c G hl)))
  · intro x y hy hxy
    rw [arranged_late _ _ _ hl _ _ hy,ite_eq_right hxy.ne',ite_eq_right (by omega),add_zero]
  intro x hx
  simp [arranged_late q c G hl x x hx]

end CriticalFeedback.Dilation
