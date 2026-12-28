module

public import Solution.ShiftTriple

/-! # Degrees and exact cross product identities of the limiting pair -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a b : ℕ} {P : Row} {lam : ℝ} {e : Leading}

theorem pair_det (P U : Row) (lam : ℝ) :
    dot (cross P (moveRow lam P)) U =
      (baseMat 2 0 0 lam (⟨P,P⟩ : Generators 3) U).det := by
  rw [← dot_cross,dot_cross_matrix]
  apply congrArg Matrix.det
  ext i j : 1
  fin_cases i
  · change P j = step lam P 0 j
    rw [step_zero]
  · change moveRow lam P j = step lam P 1 j
    rw [step,pow_one];rfl
  rfl

theorem v_bounds (hp : rowBound b P) (lam : ℝ) (j : Fin 3) :
    X * V lam P j = cross P (moveRow lam P) j ∧ (V lam P j).natDegree ≤ 2*b-2 := by
  have hg := gradeV_nat.mpr hp
  have ht := base_bounds (k := 2) (l := 0) (H := (⟨P,P⟩ : Generators 3)) (p := none)
    (Y := unitV j) rfl lam 0 hg hg (grade_unitV j)
  change X^1 ∣ _ ∧ grade (spanGrade b b 2 0) _ at ht
  rw [← pair_det,show dot (cross P (moveRow lam P)) (unitV j) = cross P (moveRow lam P) j from
    applyV_unitV _ _,spanGrade_eq,show ν 2 0 = 1 from rfl] at ht
  have hh := Xpow_div ht.1
  have hd := ht.2.quot ht.1
  rw [pow_one] at hh hd
  exact ⟨hh,grade_nat.mp (hd.mono (by omega))⟩

theorem w_bounds (hp : rowBound b P) (lam : ℝ) :
    X^3 * W lam P = dot (cross P (moveRow lam P)) (moveRow (lam^2) P) ∧
      (W lam P).natDegree ≤ 3*b-6 := by
  have hg := gradeV_nat.mpr hp
  have ht := base_bounds (k := 2) (l := 0) (H := (⟨P,P⟩ : Generators 3)) (p := some true)
    (Y := moveRow (lam^2) P) rfl lam 0 hg hg (indexedRow.dil hg _)
  change X^3 ∣ _ ∧ grade (spanGrade b b 3 0) _ at ht
  rw [← pair_det,spanGrade_eq,show ν 3 0 = 3 from rfl] at ht
  exact ⟨Xpow_div ht.1,grade_nat.mp ((ht.2.quot ht.1).mono (by omega))⟩

theorem cross_scaled (p q : RPoly) (U V : Row) (j : Fin 3) :
    cross (scaleV p U) (scaleV q V) j = p*q*cross U V j := by
  fin_cases j <;> simp [scaleV,cross] <;> ring

theorem v_cross (hp : rowBound b P) (lam : ℝ) (j : Fin 3) :
    C lam * cross (V lam P) (moveRow lam (V lam P)) j =
      X * W lam P * moveRow lam P j := by
  have he : scaleV X (V lam P) = cross P (moveRow lam P) :=
    funext fun i => (v_bounds hp lam i).1
  have hm : scaleV (C lam*X) (moveRow lam (V lam P)) =
      cross (moveRow lam P) (moveRow (lam^2) P) := by
    rw [sq,← move_mul,← cross_move,← he]
    funext i
    change C lam*X*dilHom lam (V lam P i) = dilHom lam (X*V lam P i)
    rw [map_mul,dilHom_X]
  have ht := cross_scaled X (C lam*X) (V lam P) (moveRow lam (V lam P)) j
  rw [he,hm,cross_triple,cross_dot_r,zero_mul,sub_zero,← (w_bounds hp lam).1] at ht
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℝ)))
  linear_combination -ht

theorem Leading.ok.triple (h : e.ok a) : Triple (e.P 0) (e.P 1) (e.P 2) := h.2.2.2.2.2.1
theorem Leading.ok.P_bound (h : e.ok a) : rowBound e.b e.P := h.2.2.1
theorem Leading.ok.primitive (h : e.ok a) : Primitive e.P := h.2.2.2.2.1

theorem Leading.ok.DY_ne (he : e.ok a) (ha : 1 ≤ a) (hl : lam ≠ 0) :
    Dpoly a lam e.h e.k ≠ 0 ∧ Ypoly a lam e.h e.k ≠ 0 := by
  obtain ⟨_,hb,_,_,_,_,hh,_,hn⟩ := he
  have hd : (dilate lam e.h).natDegree ≤ d a :=
    (grade_nat.mp ((grade_nat.mpr hh).dilHom lam)).trans (by omega)
  have ht (hp : dilate lam e.h = 0 ∧ dilate lam e.k = 0) : False := by
    have hz (p : RPoly) (h : dilHom lam p = 0) : p = 0 := by rw [← dilHom_inv hl p,h,map_zero]
    exact hn.elim (fun h => h (hz _ hp.1)) (fun h => h (hz _ hp.2))
  constructor
  · intro h
    exact ht (AB_inj ha (hd.trans (sizes ha).2.2.2.2.2.2.le)
      (u := 0) (v := 0) (by simp) (by rw [mul_zero,mul_zero,add_zero];exact h))
  exact fun h => ht (EQ_zero ha hd h)

theorem pairLimit : PairLimit := by
  intro a lam e ha hl hq he
  have hv := he.P_bound
  have ht : validQ lam := ⟨hl,hq⟩
  have hn := he.DY_ne ha hl.ne
  refine ⟨hn.1,hn.2,?_,?_,fun j => (v_bounds hv lam j).2,(w_bounds hv lam).2,
    fun j => (v_bounds hv lam j).1,(w_bounds hv lam).1,v_cross hv lam⟩
  · intro h
    apply cross_move_ne ht he.triple
    funext j
    rw [← (v_bounds hv lam j).1,h,Pi.zero_apply,mul_zero]
  intro h
  exact triple_shift_ne ht he.triple (by rw [← (w_bounds hv lam).1,h,mul_zero])

end CriticalFeedback.Reflection
