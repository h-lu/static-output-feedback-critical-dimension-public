module

public import Solution.PairDet
public import Solution.Nullity

/-! # Evaluation on the imaginary axis, including exceptional chart values -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {s : ℕ}

@[expose] def axisHom (y : ℝ) := eval₂RingHom Complex.ofRealHom (Complex.I * y)

theorem axis_continuous (p : RPoly) : Continuous (axis p) := by
  change Continuous (fun y => axis p y)
  simp only [axis,← eval_map]
  exact p.map Complex.ofRealHom |>.continuous.comp
    (continuous_const.mul Complex.continuous_ofReal)

theorem axis_eventually {p : RPoly} (hp : p ≠ 0) (y : ℝ) :
    ∀ᶠ z in 𝓝[≠] y, axis p z ≠ 0 := by
  have ht : Tendsto (fun z : ℝ => Complex.I * z) (𝓝[≠] y) (𝓝[≠] (Complex.I * y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.mul Complex.continuous_ofReal
      ).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e => hz (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero e))
  simp only [axis,← eval_map]
  exact ht.eventually (eventually_eval_ne (Polynomial.map_ne_zero hp) _)

theorem axis_flip (p : RPoly) (y : ℝ) :
    axisHom y (p.comp (-X)) = starRingEnd ℂ (axisHom y p) := by
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext
    simp
  change eval₂ _ _ _ = starRingEnd ℂ (eval₂ Complex.ofRealHom (Complex.I * y) p)
  rw [eval₂_comp,hom_eval₂,he]
  simp

@[expose] def polyRotate (V : Mat RPoly (s+s) s) : Mat RPoly (s+s) s :=
  stack (-(lower V).map (fun p => p.comp (-X))) ((upper V).map (fun p => p.comp (-X)))

theorem polyRotate_embed (V : Mat RPoly (s+s) s) :
    (polyRotate V).map embed = rotate (V.map embed) := by
  rw [polyRotate,map_stack,Matrix.map_neg _ (map_neg _),rotate,flip_as_hom]
  congr 1
  · apply congrArg Neg.neg
    exact Matrix.ext fun i j => (flip_embed _).symm
  exact Matrix.ext fun i j => (flip_embed _).symm

theorem polyRotate_axis (V : Mat RPoly (s+s) s) (y : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ axisHom y (beside V (polyRotate V)).det = r := by
  have he (A : Mat RPoly s s) : (A.map (fun p => p.comp (-X))).map (axisHom y) =
      (A.map (axisHom y)).map (starRingEnd ℂ) := Matrix.ext fun _ _ => axis_flip _ _
  rw [← det_map_ring,map_beside,polyRotate,map_stack,Matrix.map_neg _ (map_neg _),he,he]
  have ht : V.map (axisHom y) = stack ((upper V).map (axisHom y)) ((lower V).map (axisHom y)) :=
    (stack_upper_lower _).symm
  rw [ht,paired_blocks]
  exact qblock_nonneg _ _

theorem axis_factor_nonneg {B p : RPoly} (hp : p ≠ 0) (k : ℕ)
    (h : ∀ y, ∃ r : ℝ, 0 ≤ r ∧ axisHom y ((p * p.comp (-X))^k * B) = r) (y : ℝ) :
    (axis B y).im = 0 ∧ 0 ≤ (axis B y).re := by
  have ht : ∀ᶠ z in 𝓝[≠] y, (axis B z).im = 0 ∧ 0 ≤ (axis B z).re := by
    filter_upwards [axis_eventually hp y] with z hz
    obtain ⟨r,hr,he⟩ := h z
    rw [map_mul,map_pow,map_mul,axis_flip,Complex.mul_conj,← Complex.ofReal_pow] at he
    have hpos : 0 < Complex.normSq (axisHom z p) ^ k := pow_pos (Complex.normSq_pos.mpr hz) _
    have hb := (eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr (mul_comm _ _ |>.trans he)
    rw [← Complex.ofReal_div] at hb
    change (axisHom z B).im = 0 ∧ 0 ≤ (axisHom z B).re
    rw [hb,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,div_nonneg hr hpos.le⟩
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.comp (axis_continuous B)).continuousWithinAt
    tendsto_const_nhds (ht.mono fun _ h => h.1),
    ge_of_tendsto (Complex.continuous_re.comp (axis_continuous B)).continuousWithinAt (ht.mono fun _ h => h.2)⟩

theorem paired_axis (hs : 1 ≤ s) {Z : Blade (s+s) s} {r : Fin s → Fin (s+s)} (hr : Z r ≠ 0)
    {Y : TwinFrame s} (hy : represents Z 1 Y) {B : RPoly}
    (hb : embed B = (beside Y (rotate Y)).det) (y : ℝ) :
    (axis B y).im = 0 ∧ 0 ≤ (axis B y).re := by
  let V := Matrix.of fun (i : Fin (s+s)) (j : Fin s) => Z (Function.update r j i)
  let p := Z r
  have he : V.map embed = inChart Z r * (embed p • (1 : Mat RF s s)) := by
    rw [Matrix.mul_smul,Matrix.mul_one]
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,inChart,of_apply,V,p,Matrix.map_apply,
      mul_inv_cancel_left₀ (embed_ne_zero.mpr hr)]
  have ht : ((p * p.comp (-X))^(s-1) * B) = (beside V (polyRotate V)).det := by
    apply embed_injective
    rw [← det_map_ring,map_beside,polyRotate_embed,← detComp_flip,he,detComp_mul,det_smul,
      det_one,mul_one,Fintype.card_fin,map_pow,← mul_pow,map_mul,map_pow,map_mul,← flip_embed,
      hb,← detComp_flip]
    have hu := hy.paired hr flipHom
    rw [map_one,map_one,one_mul,one_mul] at hu
    rw [← hu,← mul_assoc,← pow_succ]
    rw [Nat.sub_add_cancel hs]
  exact axis_factor_nonneg hr (s-1) (fun z => ht ▸ polyRotate_axis V z) y

end CriticalFeedback.Dilation
