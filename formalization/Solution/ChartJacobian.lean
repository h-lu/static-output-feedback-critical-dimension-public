module

public import Solution.Density
public import Solution.PolynomialFunction

/-! The differential of a linear section on an echelon chart. -/

public section
noncomputable section
open Matrix
open scoped Classical

namespace CriticalFeedback.Degree

variable {m N k : ℕ} {ι : Type}

theorem poly_chart (I J : Pivot m N) (i : Fin N) (j : Fin m) :
    IsPoly (fun x => chart I J x i j) := by
  simp only [chart, Matrix.of_apply]
  split
  · exact IsPoly.const _
  split
  · exact IsPoly.coord _
  · exact IsPoly.const _

theorem poly_plucker (I J L : Pivot m N) : IsPoly (fun x => plucker (chart I J x) L) :=
  IsPoly.det fun i j => poly_chart I J (L.val i) j

@[expose] def chartEq (I J : Pivot m N) (H : Forms ℂ m N k) (x : Free I J → ℂ) :=
  equations H (chart I J x)

theorem poly_chartEq (I J : Pivot m N) (H : Forms ℂ m N k) (i : Fin k) :
    IsPoly (fun x => chartEq I J H x i) :=
  IsPoly.sum _ (fun L => (IsPoly.const (H i L)).mul (poly_plucker I J L))

theorem smooth_chartEq (I J : Pivot m N) (H : Forms ℂ m N k) :
    ContDiff ℂ 1 (chartEq I J H) :=
  contDiff_pi.mpr fun i => (poly_chartEq I J H i).smooth

theorem diff_chartEq (I J : Pivot m N) (H : Forms ℂ m N k) :
    Differentiable ℂ (chartEq I J H) :=
  (smooth_chartEq I J H).differentiable one_ne_zero

theorem chartEq_deriv (I J : Pivot m N) (H : Forms ℂ m N k) (x v : Free I J → ℂ)
    (i : Fin k) :
    fderiv ℂ (chartEq I J H) x v i =
      ∑ L, H i L * fderiv ℂ (fun y => plucker (chart I J y) L) x v := by
  have hd := fderiv_apply (diff_chartEq I J H x) i
  have he : fderiv ℂ (chartEq I J H) x v i =
      fderiv ℂ (fun y => chartEq I J H y i) x v := by rw [hd]; rfl
  rw [he]
  unfold chartEq equations
  rw [fderiv_fun_sum (fun L _ => ((poly_plucker I J L).diff x).const_mul (H i L)), sum_apply]
  apply Finset.sum_congr rfl
  intro L _
  rw [fderiv_const_mul ((poly_plucker I J L).diff x), smul_apply, smul_eq_mul]

@[expose] def jacobian (I J : Pivot m N) (e : Free I J ≃ Fin k)
    (H : Forms ℂ m N k) (x : Free I J → ℂ) : ℂ :=
  (LinearMap.toMatrix' ((LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap.comp
    (fderiv ℂ (chartEq I J H) x).toLinearMap)).det

theorem jacobian_iff (I J : Pivot m N) (e : Free I J ≃ Fin k)
    (H : Forms ℂ m N k) (x : Free I J → ℂ) :
    jacobian I J e H x ≠ 0 ↔ Function.Bijective (fderiv ℂ (chartEq I J H) x) := by
  let L := LinearEquiv.funCongrLeft ℂ ℂ e
  let D := fderiv ℂ (chartEq I J H) x
  let A := L.toLinearMap.comp D.toLinearMap
  have he : Function.Bijective A ↔ Function.Bijective D := L.bijective.of_comp_iff' _
  change (LinearMap.toMatrix' A).det ≠ 0 ↔ Function.Bijective D
  rw [LinearMap.det_toMatrix', Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff, LinearMap.ker_eq_bot, ← he]
  exact ⟨fun hin => ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩, fun h => h.1⟩

theorem poly_jacobian (I J : Pivot m N) (e : Free I J ≃ Fin k)
    {H : (ι → ℂ) → Forms ℂ m N k} {X : (ι → ℂ) → Free I J → ℂ}
    (hH : ∀ i L, IsPoly (fun z => H z i L)) (hX : ∀ i, IsPoly (fun z => X z i)) :
    IsPoly (fun z => jacobian I J e (H z) (X z)) := by
  apply IsPoly.det
  intro i j
  simp only [LinearMap.toMatrix'_apply]
  change IsPoly (fun z => fderiv ℂ (chartEq I J (H z)) (X z) (Pi.single j 1) (e i))
  simp_rw [chartEq_deriv]
  apply IsPoly.sum
  intro L
  exact (hH _ _).mul (((poly_plucker I J L).direction _).comp hX)

/-- Plücker linear forms realize every chart coordinate exactly. -/
theorem coordinate_forms (I J : Pivot m N) (e : Free I J ≃ Fin k) :
    ∃ H : Forms ℂ m N k, chartEq I J H = fun x i => x (e.symm i) := by
  let r := fun i : Fin k => Function.update J.val (e.symm i).val.2 (e.symm i).val.1
  choose a ha using fun i => ordered_as_form (F := ℂ) (r i)
  refine ⟨a, ?_⟩
  funext x i
  rw [chartEq, equations, ← ha, det_replace_pivot (chart_rows I J x)]
  exact congrFun (readChart_chart I J x) (e.symm i)

theorem regular_origin (I J : Pivot m N) (e : Free I J ≃ Fin k) :
    ∃ H : Forms ℂ m N k, chartEq I J H 0 = 0 ∧ jacobian I J e H 0 ≠ 0 := by
  obtain ⟨H, hH⟩ := coordinate_forms I J e
  let L := (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toContinuousLinearEquiv
  refine ⟨H, by rw [hH]; rfl, (jacobian_iff _ _ _ _ _).mpr ?_⟩
  rw [hH]
  change Function.Bijective (fderiv ℂ (⇑L) 0)
  rw [L.fderiv]
  exact L.bijective

end CriticalFeedback.Degree
