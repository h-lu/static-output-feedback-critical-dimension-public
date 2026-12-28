module

public import Solution.Scaled

/-!
# Reversal in the fixed grade

Substitution at the reciprocal is defined on the entire rational function
field. Its action on a polynomial of degree at most n is computed using
reflection in grade n, independently of its actual degree.
-/

public section
noncomputable section
open Matrix Polynomial
open scoped nonZeroDivisors

namespace CriticalFeedback.Bridge
variable {m p n N : ℕ}

theorem eval_t (f : RPoly) : f.eval₂ (algebraMap ℝ RF) t = embed f := by
  have h : (embed.comp C) = algebraMap ℝ RF := RingHom.ext embed_C
  rw [← h, t, ← hom_eval₂]
  simp

theorem eval_reflected (f : RPoly) (hf : f.natDegree ≤ n) :
    t^n * f.eval₂ (algebraMap ℝ RF) t⁻¹ = embed (reflect n f) := by
  let := invertibleOfNonzero t_ne
  have h := eval₂_reflect_mul_pow (algebraMap ℝ RF) t n (reflect n f)
    (natDegree_reflect_le.trans (max_le le_rfl hf))
  rw [reflect_reflect, invOf_eq_inv, eval_t, mul_comm] at h
  exact h

theorem eval_inv_regular :
    RPoly⁰ ≤ RF⁰.comap (eval₂RingHom (algebraMap ℝ RF) t⁻¹) := by
  intro f hf
  change f.eval₂ (algebraMap ℝ RF) t⁻¹ ∈ RF⁰
  rw [mem_nonZeroDivisors_iff_ne_zero] at hf ⊢
  intro he
  have h := eval_reflected f le_rfl
  rw [he, mul_zero] at h
  exact hf (reflect_eq_zero_iff.mp (embed_injective (h.symm.trans (_root_.map_zero embed).symm)))

@[expose] def inverseVar : RF →+* RF :=
  RatFunc.liftRingHom _ eval_inv_regular

theorem subst_inverse : subst t⁻¹ = inverseVar := by
  funext r
  exact (RatFunc.liftRingHom_apply _ eval_inv_regular r).symm

theorem inverseVar_embed (f : RPoly) :
    inverseVar (embed f) = f.eval₂ (algebraMap ℝ RF) t⁻¹ :=
  RatFunc.liftRingHom_algebraMap _ eval_inv_regular _

theorem inverseVar_real (c : ℝ) : inverseVar (algebraMap ℝ RF c) = algebraMap ℝ RF c := by
  rw [← embed_C, inverseVar_embed, eval₂_C, embed_C]

theorem inverseVar_t : inverseVar t = t⁻¹ := by
  rw [t, inverseVar_embed, eval₂_X]
  rfl

theorem ratDet_inverse (R : Mat RF m N) (Y : Mat ℝ N m) :
    ratDet (R.map (subst t⁻¹)) Y = inverseVar (ratDet R Y) := by
  have hc : (Y.map (algebraMap ℝ RF)).map inverseVar = Y.map (algebraMap ℝ RF) := by
    apply Matrix.ext
    intro i j
    exact inverseVar_real _
  rw [subst_inverse, ratDet, ratDet, ← det_map_ring, Matrix.map_mul, hc]

theorem reverse_identity {k : ℤ} {V : Mat RF m (m+p)} {Y : BasisMat ℝ m p} (hm : 0 < m)
    {f : RPoly} (hf : f.natDegree ≤ m*p) (he : scaled k V Y = embed f) :
    ratDet (reciprocalRows k V) Y = embed (reflect (m*p) f) := by
  have hr : reciprocalRows k V =
      scaleRow m (t^((m*p : ℕ) - k : ℤ)) * V.map (subst t⁻¹) := by
    apply Matrix.ext
    intro i j
    rw [scaleRow, diagonal_mul]
    rfl
  have hp : ratDet (reciprocalRows k V) Y =
      t^((m*p : ℕ) - k : ℤ) * inverseVar (ratDet V Y) := by
    rw [hr, ← ratDet_inverse, ratDet, Matrix.mul_assoc, Matrix.det_mul, scaleRow_det hm]
    rfl
  rw [hp, ← eval_reflected f hf, ← inverseVar_embed, ← he, scaled, _root_.map_mul,
    map_zpow₀, inverseVar_t, _root_.inv_zpow, zpow_sub₀ t_ne, zpow_natCast,
    div_eq_mul_inv, mul_assoc]

theorem reverseTest : ReverseTest := by
  intro m p k V hm _ h
  have ha (Y : BasisMat ℝ m p) (hy : Frame Y) :
      ∃ f : RPoly, f.natDegree ≤ m*p ∧ scaled k V Y = embed f ∧
        ratDet (reciprocalRows k V) Y = embed (reflect (m*p) f) ∧
        0 < (reflect (m*p) f).natDegree := by
    obtain ⟨f,hf,he,ho⟩ := h Y hy
    exact ⟨f,hf,he,reverse_identity hm hf he,positive_reflect ho⟩
  refine ⟨⟨?_, ?_⟩, ha⟩
  · intro I
    by_cases hi : Function.Injective I
    · obtain ⟨f,hf,_,he,_⟩ := ha _ (selection_frame hi)
      rw [ratDet_selection] at he
      exact ⟨_, natDegree_reflect_le.trans (max_le le_rfl hf), he⟩
    · exact ⟨0, by simp, by rw [zero_minor_of_noninjective _ hi, _root_.map_zero]⟩
  · intro Y hy c hc
    obtain ⟨f,_,_,he,hd⟩ := ha Y hy
    have ht := embed_injective (he.symm.trans (hc.trans (embed_C c).symm))
    rw [ht, natDegree_C] at hd
    exact lt_irrefl _ hd

theorem missing_polynomial {V : Mat RPoly m (m+p)} (h : Excludes V) :
    Missing 0 (V.map embed) := by
  intro Y hy
  refine ⟨_, entriesLE_planeDet h.1 Y, ?_, h.2 Y hy⟩
  have he : V.map embed = (1 : Mat RF m m) * V.map embed := (Matrix.one_mul _).symm
  rw [scaled, zpow_zero, one_mul, factor_ratDet he, det_one, one_mul]

theorem changesOfVariable : ChangesOfVariable := by
  intro m p hm hp
  refine ⟨fun _ h => missing_polynomial h, ?_⟩
  intro R h
  obtain ⟨V,_,a,_,_,_,_,hminor,hd,_⟩ := saturation m p hm hp R h
  have he (Y : BasisMat ℝ m p) :
      ratDet R Y = embed (C a * planeDet V Y) := by
    rw [ratDet, det_mul_expand, planeDet, det_mul_expand, _root_.map_mul, embed_C,
        _root_.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold minor at hminor
    rw [hminor, _root_.map_mul, _root_.map_prod, mul_assoc]
    simp only [Matrix.map_apply, embed_C]
  have ha (Y : BasisMat ℝ m p) (_hy : Frame Y) :
      ∃ f : RPoly, f.natDegree ≤ m*p ∧ ratDet R Y = embed f ∧
        scaled (m*p : ℕ) (R.map (subst t⁻¹)) Y = embed (reflect (m*p) f) := by
    have hb := natDegree_C_mul_le a (planeDet V Y) |>.trans (plane_degree V hd Y)
    refine ⟨_,hb,he Y,?_⟩
    rw [scaled, zpow_natCast, ratDet_inverse, he, inverseVar_embed, eval_reflected _ hb]
  refine ⟨?_, ha⟩
  intro Y hy
  obtain ⟨f,hf,heq,hs⟩ := ha Y hy
  refine ⟨_, natDegree_reflect_le.trans (max_le le_rfl hf), hs, ?_⟩
  intro c hc
  have ht := congrArg (reflect (m*p)) hc
  rw [reflect_reflect, ← reflect_C, reflect_reflect] at ht
  exact h.2 Y hy c (by rw [heq, ht, embed_C])

end CriticalFeedback.Bridge
