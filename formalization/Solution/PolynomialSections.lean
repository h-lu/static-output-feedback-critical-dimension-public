module

public import Support.Bridge
public import Solution.Positive

/-!
# Polynomial images of arbitrary planes, §2

Recover the coefficients in the Plücker expansion by evaluation at coordinate
frames. This works over both fields and does not require bounds on the entries
of the polynomial matrix. The equations for a line use any nonzero pivot.
-/

public section
noncomputable section

open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback.Bridge
open Degree
variable {F : Type} [Field F] {m N p n : ℕ}

theorem planeScaling : PlaneScaling := by
  intro F _ m p V
  refine ⟨planeDet_mul V, ?_, ?_⟩
  · intro W
    obtain ⟨Y,hy,hw⟩ := exists_frame_le W.property.ge
    exact ⟨Y,hy,Submodule.eq_of_le_of_finrank_le hw (W.property.trans hy.symm).le⟩
  · intro Y Z _ hz he
    obtain ⟨D,hd,rfl⟩ := (change_basis hz).mp he
    exact ⟨_,hd,planeDet_mul V Y D⟩

theorem plucker_selection (F : Type) [Field F] (I J : Pivot m N) :
    plucker (selection F I.val) J = if J = I then 1 else 0 := by
  change ((1 : Mat F N N).submatrix J.val I.val).det = _
  split_ifs with h
  · subst J
    rw [Matrix.submatrix_one _ I.property.injective, det_one]
  · by_contra hn
    apply h
    apply Subtype.ext
    apply (J.property.range_inj_of_wellFoundedLT I.property).mp
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      by_contra he
      exact hn (det_eq_zero_of_row_eq_zero i fun j =>
        one_apply_ne fun h' => he ⟨j,h'.symm⟩)
    · rintro ⟨j,rfl⟩
      by_contra he
      exact hn (det_eq_zero_of_column_eq_zero j fun i =>
        one_apply_ne fun h' => he ⟨i,h'⟩)

theorem cauchy_binet (V : Mat (Polynomial F) m N) (Y : Mat F N m) :
    planeDet V Y = ∑ I : Pivot m N, minor V I.val * C (plucker Y I) := by
  choose b hb using (ordered_as_form (F := F) (N := N) (m := m))
  let P := fun I : Pivot m N =>
    ∑ r : Fin m → Fin N, (∏ i, V i (r i)) * C (b r I)
  have h (Z : Mat F N m) : planeDet V Z = ∑ I, P I * C (plucker Z I) := by
    simp only [planeDet_expand, hb, smul_eq_C_mul, _root_.map_sum, _root_.map_mul,
      P, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hc (I : Pivot m N) : minor V I.val = P I := by
    rw [← planeDet_selection, h]
    simp [plucker_selection, apply_ite C]
  simp_rw [hc]
  exact h Y

theorem plane_degree (V : Mat (Polynomial F) m N) (hv : minorsLE n V) (Y : Mat F N m) :
    (planeDet V Y).natDegree ≤ n := by
  rw [cauchy_binet]
  exact natDegree_sum_le_of_forall_le _ _ fun I _ =>
    (natDegree_mul_C_le _ _).trans (hv I.val)

theorem minorForms : MinorForms :=
  fun _ _ _ _ V hv Y => ⟨cauchy_binet V Y, plane_degree V hv Y⟩

theorem plane_coeff (V : Mat (Polynomial F) m N) (Y : Mat F N m) (k : ℕ) :
    (planeDet V Y).coeff k = ∑ I : Pivot m N, (minor V I.val).coeff k * plucker Y I := by
  rw [cauchy_binet, finsetSum_coeff]
  simp only [coeff_mul_C]

theorem proportional {P T : Polynomial F} (hd : P.natDegree ≤ n) (ht : T.natDegree ≤ n)
    (j : Fin (n+1)) (hj : T.coeff j.val ≠ 0) :
    (∀ i, let k := (j.succAbove i).val
          T.coeff j.val * P.coeff k - T.coeff k * P.coeff j.val = 0) ↔
      ∃ c : F, P = C c * T := by
  constructor
  · intro he
    refine ⟨P.coeff j.val / T.coeff j.val,
      (ext_iff_natDegree_le hd ((natDegree_C_mul_le _ _).trans ht)).mpr ?_⟩
    intro k hk
    rw [coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hj]
    have h (l : Fin (n+1)) : P.coeff l.val * T.coeff j.val = P.coeff j.val * T.coeff l.val := by
      by_cases e : l = j
      · rw [e]
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e
      rw [mul_comm, mul_comm (P.coeff j.val)]
      exact sub_eq_zero.mp (he i)
    exact h ⟨k,Nat.lt_succ_of_le hk⟩
  · rintro ⟨c,rfl⟩ i
    dsimp
    rw [coeff_C_mul, coeff_C_mul]
    ring

theorem lineForms : LineForms := by
  intro m p V T hv _ ht j hj
  let H : Forms ℝ m (m+p) (m*p) := fun i I =>
    let k := (j.succAbove i).val
    T.coeff j.val * (minor V I.val).coeff k - T.coeff k * (minor V I.val).coeff j.val
  refine ⟨H, fun Y => ?_⟩
  have he (i : Fin (m*p)) : equations H Y i =
      T.coeff j.val * (planeDet V Y).coeff (j.succAbove i).val -
        T.coeff (j.succAbove i).val * (planeDet V Y).coeff j.val := by
    simp only [equations,H,plane_coeff,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨he,?_⟩
  rw [← proportional (plane_degree V hv.2.1 Y) ht j hj]
  simp only [funext_iff, he, Pi.zero_apply]

theorem oddPolynomial : OddPolynomial := by
  intro m p hm hp ho V hv hb T hn ht
  let j : Fin (m*p+1) := ⟨T.natDegree,Nat.lt_succ_of_le ht⟩
  have hj : T.coeff j.val ≠ 0 := leadingCoeff_ne_zero.mpr hn
  obtain ⟨H,he⟩ := lineForms m p V T hv hn ht j hj
  obtain ⟨Y,hy,hY⟩ := (approximation m p hm hp).2.2 ho H
  obtain ⟨c,hc⟩ := (he Y).2.mp hY
  refine ⟨Y,c,stiefel_frame hy,?_,hc⟩
  rintro rfl
  exact hb Y (stiefel_frame hy) (by simpa using hc)

end CriticalFeedback.Bridge
