module

public import Solution.PolynomialRecovery
public import Solution.NormalizeCofactor

/-! # Paired determinants on the entire Grassmannian -/

public section
noncomputable section
open Matrix Polynomial Filter
namespace CriticalFeedback.Dilation
open Bridge
variable {s : ℕ}

theorem paired_blocks {R : Type} [CommRing R] (A B C D : Mat R s s) :
    (beside (stack A C) (stack B D)).det = (fromBlocks A B C D).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext i j
  cases i <;> cases j <;> simp only [submatrix_apply,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,beside_left,beside_right,stack_top,stack_bottom,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]

theorem det_pair_mul {R : Type} [CommRing R] (Y V : Mat R (s+s) s) (D E : Mat R s s) :
    (beside (Y*D) (V*E)).det = D.det * E.det * (beside Y V).det := by
  have he : beside (Y*D) (V*E) = beside Y V *
      stack (beside D (0 : Mat R s s)) (beside 0 E) := by
    rw [beside_mul_stack,mul_beside,mul_beside,Matrix.mul_zero,Matrix.mul_zero]
    ext i j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases j <;> simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      Matrix.add_apply,beside_left,beside_right,Matrix.zero_apply,add_zero,zero_add]
  rw [he,Matrix.det_mul,stack_beside_det,mul_comm]

@[expose] def turnPlane (a : RF) (V : TwinFrame s) : TwinFrame s :=
  stack (-(lower V - (t+a) • (subdiags s 1 * upper V))) (upper V)

@[expose] def detComp (f : RF →+* RF) (Y : TwinFrame s) :=
  (beside Y (turnPlane (f t) (Y.map f))).det

theorem detComp_flip (Y : TwinFrame s) :
    detComp flipHom Y = (beside Y (rotate Y)).det := by
  simp only [detComp,turnPlane,flip_t,add_neg_cancel,zero_smul,sub_zero,rotate,flip_as_hom]
  rfl

theorem detComp_omega {q : ℝ} (hq : q ≠ 0) (c : ℝ) (G : Graph) (s : ℕ) :
    detComp (twisted hq c 1) (omegaGraph s q c G) =
      (1 + sharpA s q c G * shortA s q c G).det := by
  have he : twisted hq c 1 t = embed (φ q c 1) := by
    change twisted hq c 1 (embed X) = _
    rw [twisted_embed,X_comp]
  rw [detComp,turnPlane,omegaGraph,map_stack,Matrix.map_one _ (map_zero _) (map_one _),
    upper_stack,lower_stack,Matrix.mul_one,he,paired_blocks,det_fromBlocks_one₂₂,
    Matrix.neg_mul,sub_neg_eq_add,sharpA,twist_eq hq]

theorem turnPlane_mul (a : RF) (V : TwinFrame s) (D : Mat RF s s) :
    turnPlane a (V*D) = turnPlane a V * D := by
  simp only [turnPlane,stack_mul,upper_mul,lower_mul,Matrix.neg_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc]

theorem detComp_mul (f : RF →+* RF) (Y : TwinFrame s) (D : Mat RF s s) :
    detComp f (Y*D) = D.det * f D.det * detComp f Y := by
  rw [detComp,Matrix.map_mul,turnPlane_mul,det_pair_mul,det_map_ring]
  rfl

theorem represents.paired {w : Blade (s+s) s} {Y : TwinFrame s} {a : RPoly}
    (h : represents w a Y) {r : Fin s → Fin (s+s)} (hr : w r ≠ 0) (f : RF →+* RF) :
    embed (w r) * f (embed (w r)) * detComp f (inChart w r) =
      embed a * f (embed a) * detComp f Y := by
  have hd := h.pivot hr
  have he := (map_ne_zero_iff _ f.injective).mpr hd
  rw [h.chart hr,normalizedBasis,detComp_mul,det_nonsing_inv,Ring.inverse_eq_inv,h r,
    map_mul,map_inv₀]
  field_simp

theorem MatLim.paired {q c : ℕ → ℝ} (h : approach q c)
    {Y : ℕ → TwinFrame s} {V : TwinFrame s}
    (hy : MatLim Y V) (hv : MatLim (fun i => (Y i).map (moving h i)) (V.map flipHom)) :
    FracLim atTop (fun i => detComp (moving h i) (Y i)) (detComp flipHom V) :=
  (hy.cols ((hv.bot.sub (((MatLim.const _).mul hv.top).smul
    ((FracLim.const _ t).add h.variable))).neg.rows hv.top)).det

theorem normalizedGraphs.paired {q c : ℕ → ℝ} {d : Size} {l : Block}
    {G : ℕ → Graph} {Ω : ℕ → Blade (s+s) s} {Z : Blade (s+s) s}
    (h : normalizedGraphs d l s q c G Ω Z) {Y : TwinFrame s} (hy : represents Z 1 Y) :
    FracLim atTop (fun i => coeffB s (q i) (c i) (G i)) (beside Y (rotate Y)).det := by
  obtain ⟨r,hr⟩ := mass_ne (h.mass.trans_ne one_ne_zero)
  have hp := hy.paired hr flipHom
  rw [map_one,map_one,one_mul,one_mul,detComp_flip Y] at hp
  rw [← hp]
  have ht : MatLim (fun i => inChart (Ω i) r) (inChart Z r) := h.2.2.chart hr
  apply (((FracLim.polynomial (h.2.2 r).coeffs).mul (h.1.flip (h.2.2 r))).mul
    (ht.paired h.1 (moving_chart h.1 h.2.2 hr))).congr
  filter_upwards [(h.2.2 r).coeffs.eventually_ne hr] with i hi
  have hs : represents (Ω i) (G i).w (omegaGraph s (q i) (c i) (G i)) := (h.2.1 i).2.1
  exact (hs.paired hi (moving h.1 i)).trans (by
    rw [moving,detComp_omega,coeffB,twist_eq (h.1.1 i).1.ne])

end CriticalFeedback.Dilation
