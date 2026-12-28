module

public import Solution.GeneralCount

/-! The special hyperplane and the exact differential along each predecessor. -/

public section
noncomputable section
open Matrix
open scoped Classical

namespace CriticalFeedback.Degree

variable {m N k : ℕ} {I J : Pivot m N} {H : Forms ℂ m N k}

@[expose] def special (I : Pivot m N) (H : Forms ℂ m N k) : Forms ℂ m N (k+1) :=
  Fin.cons (α := fun _ => Pivot m N → ℂ) (fun L => if L = I then 1 else 0) H

@[simp] theorem special_zero (I : Pivot m N) (H : Forms ℂ m N k) (Y : Mat ℂ N m) :
    equations (special I H) Y 0 = plucker Y I := by
  simp [equations, special, ite_mul]

@[simp] theorem special_succ (I : Pivot m N) (H : Forms ℂ m N k) (Y : Mat ℂ N m) (i : Fin k) :
    equations (special I H) Y i.succ = equations H Y i := by
  simp [equations, special]

theorem special_iff (I : Pivot m N) (H : Forms ℂ m N k) (Y : Mat ℂ N m) :
    equations (special I H) Y = 0 ↔ plucker Y I = 0 ∧ equations H Y = 0 := by
  constructor
  · intro h
    exact ⟨(special_zero I H Y).symm.trans (congrFun h 0),
      funext fun i => (special_succ I H Y i).symm.trans (congrFun h _)⟩
  · rintro ⟨h,h'⟩
    funext i
    cases i using Fin.cases <;> simp [h,h']

/-- Zero extension of the predecessor coordinates. -/
@[expose] def extendChart (I J : Pivot m N) : (Free J J → ℂ) →L[ℂ] (Free I J → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => readChart I J (chart J J x)
    map_add' := by
      intro x y
      funext u
      have hn : u.val.1 ≠ J.val u.val.2 := fun e => u.property.1 ⟨_,e.symm⟩
      simp only [readChart, chart, Matrix.of_apply, ite_eq_right hn, Pi.add_apply]
      split <;> simp; rfl
    map_smul' := by
      intro c x
      funext u
      have hn : u.val.1 ≠ J.val u.val.2 := fun e => u.property.1 ⟨_,e.symm⟩
      simp only [readChart, chart, Matrix.of_apply, ite_eq_right hn, Pi.smul_apply]
      split <;> simp; rfl }

theorem chart_extend (h : Precedes J I) (x : Free J J → ℂ) :
    chart I J (extendChart I J x) = chart J J x :=
  chart_eq_of_schubert h.adjacent (chart_rows _ _ _)
    ((chart_pivots J x).inSchubert.mono h.1)

theorem extra_slot (h : Precedes J I) :
    ∃ u : Free I J, ∀ x, plucker (chart I J x) I = x u := by
  obtain ⟨l,hl,he⟩ := cover_coordinate h
  have hne : I.val l ∉ Set.range J.val := by
    rintro ⟨j,hj⟩
    rcases le_or_gt j l with hle|hlt
    · have := J.property.monotone hle
      omega
    · exact (h.adjacent.2 _ _ hlt).ne hj.symm
  let u : Free I J := ⟨(I.val l,l), hne, le_rfl⟩
  exact ⟨u,fun x => (he x).trans (congrFun (readChart_chart I J x) u)⟩

theorem slice_range (h : Precedes J I) {x : Free I J → ℂ}
    (hz : plucker (chart I J x) I = 0) :
    ∃ y, extendChart I J y = x := by
  obtain ⟨K,hk,hs⟩ := (schubert_boundary (chart_schubert h.1 x)).mp hz
  have hj : plucker (chart I J x) J ≠ 0 := by
    rw [plucker,chart_rows,det_one]
    exact one_ne_zero
  have he : J = K := (hs.2 J hj).eq_of_weight_le (by have := h.2; have := hk.2; omega)
  subst K
  obtain ⟨y,hy,-⟩ := (schubert_iff_chart (adjacent_self _) (chart_rows _ _ _)).mp hs
  exact ⟨y, chart_injective I J ((chart_extend h y).trans hy)⟩

theorem special_transverse (h : Precedes J I) (hw : weight I = k+1)
    {x : Free J J → ℂ} (hd : Function.Bijective (fderiv ℂ (chartEq J J H) x)) :
    Function.Bijective (fderiv ℂ (chartEq I J (special I H)) (extendChart I J x)) := by
  let L := extendChart I J
  let f := chartEq I J (special I H)
  let g := chartEq J J H
  let D := fderiv ℂ f (L x)
  have df : DifferentiableAt ℂ f (L x) := diff_chartEq _ _ _ _
  have dg : DifferentiableAt ℂ g x := diff_chartEq _ _ _ _
  obtain ⟨u,hu⟩ := extra_slot h
  let π : (Free I J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj u
  have h0 : (fun z => f z 0) = ⇑π := funext fun z => (special_zero I H _).trans (hu z)
  have ha (v : Free I J → ℂ) : D v 0 = v u := by
    have he := fderiv_apply df 0
    rw [h0, π.fderiv] at he
    exact congrArg (fun A : (Free I J → ℂ) →L[ℂ] ℂ => A v) he.symm
  have hb (v : Free J J → ℂ) (i : Fin k) : D (L v) i.succ = fderiv ℂ g x v i := by
    have he : (fun z => f (L z) i.succ) = fun z => g z i := by
      funext z
      simp only [f,g,L,chartEq,chart_extend h,special_succ]
    have dfi : DifferentiableAt ℂ (fun z => f z i.succ) (L x) := (differentiableAt_pi.mp df) _
    have hc : fderiv ℂ (fun z => f (L z) i.succ) x =
        (fderiv ℂ (fun z => f z i.succ) (L x)).comp L :=
      (dfi.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    rw [he, fderiv_apply dg, fderiv_apply df] at hc
    exact congrArg (fun A : (Free J J → ℂ) →L[ℂ] ℂ => A v) hc.symm
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    obtain ⟨y,rfl⟩ := slice_range h ((hu v).trans ((ha v).symm.trans (congrFun hv 0)))
    have hz : y = 0 := hd.1 (by
      rw [map_zero]
      exact funext fun i => (hb y i).symm.trans (congrFun hv _))
    rw [hz,map_zero]
  have heq : Module.finrank ℂ (Free I J → ℂ) = Module.finrank ℂ (Fin (k+1) → ℂ) := by
    rw [Module.finrank_pi,Module.finrank_pi,card_free h.adjacent,hw,Fintype.card_fin]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
    (f := D.toLinearMap)).mp hinj⟩

end CriticalFeedback.Degree
