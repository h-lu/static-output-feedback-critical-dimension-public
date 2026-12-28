module

public import Solution.ComplexSign

/-! # Even complex nullity from the conjugate-linear map on the kernel -/

public section
noncomputable section
open Matrix Module
namespace CriticalFeedback.Dilation
variable {m n : ℕ}

@[expose] def conjugateAction (A : Mat ℂ n n) (Y : Mat ℂ n m) :=
  (A*Y).map (starRingEnd ℂ)

theorem conjugate_twice_action (A : Mat ℂ n n) (Y : Mat ℂ n m) :
    conjugateAction A (conjugateAction A Y) = (A.map star * A) * Y := by
  rw [conjugateAction,Matrix.map_mul,conjugateAction,conjugate_twice,Matrix.mul_assoc]
  rfl

theorem invariant_kernel (A : Mat ℂ n n) (Y : Mat ℂ n m) :
    spanCols Y ≤ LinearMap.ker (1 + A.map star * A).toLin' ↔
      conjugateAction A (conjugateAction A Y) = -Y := by
  rw [spanCols_le_ker,Matrix.add_mul,Matrix.one_mul,conjugate_twice_action,add_comm,
    ← eq_neg_iff_add_eq_zero]

theorem even_action (D : Mat ℂ m m) (h : D * D.map (starRingEnd ℂ) = -1) : Even m := by
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,det_map_ring,Complex.mul_conj,det_neg,Fintype.card_fin,det_one,mul_one] at he
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at he
  have hr := congrArg Complex.re he
  simp at hr
  linarith [Complex.normSq_nonneg D.det]

theorem nullity_even (A : Mat ℂ n n) :
    Even (finrank ℂ (LinearMap.ker (1 + A.map star * A).toLin')) := by
  let K := LinearMap.ker (1 + A.map star * A).toLin'
  obtain ⟨Y,hy,hw⟩ := exists_frame_le (W := K) le_rfl
  have he : spanCols Y = K := Submodule.eq_of_le_of_finrank_le hw hy.ge
  have ht := (invariant_kernel A Y).mp hw
  have hk : spanCols (conjugateAction A Y) ≤ spanCols Y := by
    rw [he]
    apply (invariant_kernel A _).mpr
    rw [ht,conjugateAction,Matrix.mul_neg,Matrix.map_neg _ (map_neg _)]
    rfl
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp hk
  obtain ⟨P,hP⟩ := hy.leftInverse
  have ha : conjugateAction A (Y*D) = conjugateAction A Y * D.map (starRingEnd ℂ) := by
    rw [conjugateAction,← Matrix.mul_assoc,Matrix.map_mul];rfl
  rw [hD,ha,hD,Matrix.mul_assoc] at ht
  have hh := congrArg (fun B => P * B) ht
  rw [← Matrix.mul_assoc,hP,Matrix.one_mul,Matrix.mul_neg,hP] at hh
  exact even_action D hh

theorem nullity : Nullity := by
  intro s A W
  obtain ⟨r,hr,he⟩ := qblock_nonneg (1 : Mat ℂ s s) A
  rw [qblock,Matrix.map_one _ (map_zero _) (map_one _),det_fromBlocks_one₂₂,
    Matrix.neg_mul,sub_neg_eq_add] at he
  change W.det = _ at he
  exact ⟨by rw [he,Complex.ofReal_im],by rw [he,Complex.ofReal_re];exact hr,nullity_even A⟩

end CriticalFeedback.Dilation
