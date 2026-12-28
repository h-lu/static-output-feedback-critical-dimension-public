module

public import Solution.PolynomialSections

/-!
# Saturating a scaled rational determinant

All ordered minors have the same multiplier, even when the determinant on
a particular coordinate tuple vanishes. Saturation and row reduction force
the multiplier to be a unit and give a basis with the two required ranks.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Bridge

variable {m p N : ℕ} {k : ℤ}

theorem t_ne : t ≠ 0 := embed_ne_zero.mpr X_ne_zero

theorem ratDet_selection (V : Mat RF m N) (r : Fin m → Fin N) :
    ratDet V (selection ℝ r) = minor V r := by
  rw [ratDet, selection, ← submatrix_map, Matrix.map_one _
    (_root_.map_zero (algebraMap ℝ RF)) (_root_.map_one (algebraMap ℝ RF))]
  have he := Matrix.submatrix_mul V (1 : Mat RF N N) id id r Function.bijective_id
  rw [submatrix_id_id, Matrix.mul_one] at he
  rw [← he]
  rfl

theorem Missing.minors {V : Mat RF m (m+p)} (h : Missing k V)
    (I : Fin m → Fin (m+p)) :
    ∃ f : RPoly, f.natDegree ≤ m*p ∧ t^k * minor V I = embed f := by
  by_cases hi : Function.Injective I
  · obtain ⟨f,hf,he,_⟩ := h _ (selection_frame hi)
    rw [scaled, ratDet_selection] at he
    exact ⟨f,hf,he⟩
  · exact ⟨0,by simp,by rw [zero_minor_of_noninjective _ hi, mul_zero, _root_.map_zero]⟩

theorem Missing.det_ne {V : Mat RF m (m+p)} (h : Missing k V)
    {Y : BasisMat ℝ m p} (hy : Frame Y) : ratDet V Y ≠ 0 := by
  obtain ⟨f,_,he,ho⟩ := h Y hy
  intro hz
  rw [scaled, hz, mul_zero] at he
  exact ho 0 (by rw [C_0, zero_mul]; exact embed_injective (by rw [← he, _root_.map_zero]))

theorem Missing.rank {V : Mat RF m (m+p)} (h : Missing k V) : V.rank = m := by
  have ht := frame_iff_det.mpr (h.det_ne (frame_graph (0 : Gain m p)))
  exact Nat.le_antisymm V.rank_le_height (ht.ge.trans (rank_mul_le_left _ _))

@[expose] def scaleRow (m : ℕ) (b : RF) : Mat RF m m :=
  diagonal fun i => if i.val = 0 then b else 1

theorem scaleRow_det (hm : 0 < m) (b : RF) : (scaleRow m b).det = b := by
  rw [scaleRow, det_diagonal, Finset.prod_eq_single (⟨0,hm⟩ : Fin m)]
  · simp
  · exact fun i _ hi => ite_eq_right (fun e => hi (Fin.ext e))
  · simp

theorem stack_unimodular {U : Mat RPoly m m} {W : Mat RPoly m (m+p)}
    {T : Mat RPoly p (m+p)} (hU : Unimodular U) (h : Unimodular (stack W T)) :
    Unimodular (stack (U * W) T) := by
  let D := stack (beside U (0 : Mat RPoly m p)) (beside (0 : Mat RPoly p m) (1 : Mat RPoly p p))
  have hu : Unimodular D := by
    obtain ⟨b, hb, he⟩ := hU
    exact ⟨b, hb, by rw [show D.det = U.det * (1 : Mat RPoly p p).det from
      stack_beside_det _ _ _, det_one, mul_one, he]⟩
  have he : D * stack W T = stack (U * W) T := by
    simp [D, stack_mul, beside_mul_stack]
  rw [← he]
  exact hu.mul h

theorem after_reduction {U : Mat RPoly m m} {W : Mat RPoly m N} (hu : IsUnit U.det)
    (v : Fin N → RPoly) :
    (∃ a : Fin m → RPoly, a ᵥ* W = v) ↔ ∃ u : Fin m → RPoly, u ᵥ* (U * W) = v := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* U⁻¹, by rw [vecMul_vecMul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* U, vecMul_vecMul _ _ _⟩

theorem scaledMinors : ScaledMinors := by
  intro m p k V hm hp h
  refine ⟨h.minors, ?_⟩
  obtain ⟨W,T,Q,hu,hv,⟨u,hbez⟩,hn,he⟩ := Lattice.completed h.rank
  let D := scaleRow m (t^k)
  have he' : D * V = (D * Q) * W.map embed := by rw [he, Matrix.mul_assoc]
  have hD : D.det = t^k := scaleRow_det hm _
  have hm' : rationalMinors (m*p) (D * V) := by
    intro I
    rw [minor_left, hD]
    exact h.minors I
  obtain ⟨f,hf,hd⟩ := common_polynomial hbez he' hm'
  rw [Matrix.det_mul, hD] at hf
  have hfn : f ≠ 0 := embed_ne_zero.mp (hf ▸ mul_ne_zero (zpow_ne_zero k t_ne) hn)
  have hb : BaseFree W := by
    intro Y hy hz
    exact h.det_ne hy (by rw [factor_ratDet he, hz, _root_.map_zero, mul_zero])
  obtain ⟨hmin,hconst⟩ := remove_factor hm hp hb hfn hd
  obtain ⟨U,hU,hent,hr,⟨J,hJ⟩,hat⟩ := rowReduction m p hm hp W hb hmin
  obtain ⟨b,hb',hdet⟩ := show Unimodular U from hU
  have hunit : IsUnit U.det := hdet.symm ▸ (isUnit_iff_ne_zero.mpr hb').map C
  let a := f.coeff 0 / b
  have ha : a ≠ 0 := div_ne_zero (fun hz => hfn (by rw [hconst, hz, C_0])) hb'
  have hq : t^k * Q.det = algebraMap ℝ RF a * embed U.det := by
    rw [hf, hdet, embed_C, ← _root_.map_mul, show a * b = f.coeff 0 from div_mul_cancel₀ _ hb']
    exact (congrArg embed hconst).trans (embed_C _)
  have hplane (Y : BasisMat ℝ m p) :
      scaled k V Y = algebraMap ℝ RF a * embed (planeDet (U * W) Y) := by
    rw [scaled, factor_ratDet he, ← mul_assoc, hq, planeDet, planeDet, Matrix.mul_assoc,
      Matrix.det_mul, _root_.map_mul, mul_assoc]
  refine ⟨U * W, T, a, stack_unimodular hU hu, ha,
    fun v => (hv v).trans (after_reduction hunit v), ?_, hplane, ?_, ⟨hent,?_⟩, hr, (hat 0).1⟩
  · intro I
    rw [he, minor_left, minor_map, ← mul_assoc, hq, minor_left, _root_.map_mul, mul_assoc]
  · refine ⟨?_, fun I => (hU.minor_degree W I).le.trans (hmin I),
      J, (hU.minor_degree W J).trans hJ⟩
    intro g hg
    apply isUnit_of_dvd_one
    rw [← hbez]
    apply Finset.dvd_sum
    intro I _
    have hi := hg I
    rw [minor_left] at hi
    exact dvd_mul_of_dvd_right (hunit.dvd_mul_left.mp hi) _
  · intro Y hy c heq
    obtain ⟨g,_,heg,hog⟩ := h Y hy
    apply hog (a*c)
    apply embed_injective
    rw [← heg, hplane, heq, _root_.map_mul C, mul_assoc]
    simp only [_root_.map_mul, embed_C]

theorem proposition21 : Proposition21 := by
  intro m p hm hp V k h
  obtain ⟨W,_,_,_,_,_,_,_,_,hex,_⟩ := (scaledMinors m p k V hm hp h).2
  exact transfer m p hm hp W hex

end CriticalFeedback.Bridge
