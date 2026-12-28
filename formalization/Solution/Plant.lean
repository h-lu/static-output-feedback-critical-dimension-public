module

public import Solution.Spectrum
public import Support.Transfer

/-! # Transposition, translation and the two consequences for density -/

public section
noncomputable section

namespace CriticalFeedback
open Matrix Polynomial Set
variable {m p : ℕ}

theorem continuous_swapPlant : Continuous (swapPlant (m := m) (p := p)) := by
  unfold swapPlant
  exact (continuous_fst.matrix_transpose.matrix_submatrix _ _).prodMk
    ((continuous_snd.snd.matrix_transpose.matrix_submatrix _ _).prodMk
      (continuous_snd.fst.matrix_transpose.matrix_submatrix _ _))

@[simp]
theorem swapPlant_swapPlant (S : Plant m p) : swapPlant (swapPlant S) = S := by
  ext <;> simp [swapPlant, finCongr]

@[expose] def swapHomeomorph (m p : ℕ) : Plant m p ≃ₜ Plant p m where
  toFun := swapPlant
  invFun := swapPlant
  left_inv := swapPlant_swapPlant
  right_inv := swapPlant_swapPlant
  continuous_toFun := continuous_swapPlant
  continuous_invFun := continuous_swapPlant

theorem closedLoop_swap (S : Plant m p) (K : Gain m p) :
    closedLoop (swapPlant S) Kᵀ =
      let e := finCongr (Nat.mul_comm m p)
      (closedLoop S K)ᵀ.submatrix e.symm e.symm := by
  let e := finCongr (Nat.mul_comm m p)
  simp only [swapPlant, closedLoop, transpose_add, transpose_mul, submatrix_add]
  rw [← Matrix.mul_assoc]
  change _ = S.1ᵀ.submatrix e.symm e.symm + (S.2.2ᵀ * Kᵀ * S.2.1ᵀ).submatrix e.symm e.symm
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]

theorem charpoly_swap (S : Plant m p) (K : Gain m p) :
    (closedLoop (swapPlant S) Kᵀ).charpoly = (closedLoop S K).charpoly := by
  rw [closedLoop_swap]
  let e := finCongr (Nat.mul_comm m p)
  change ((reindex e e) (closedLoop S K)ᵀ).charpoly = _
  rw [charpoly_reindex, charpoly_transpose]

theorem spectrum_swap (S : Plant m p) (K : Gain m p) :
    complexSpectrum (closedLoop (swapPlant S) Kᵀ) = complexSpectrum (closedLoop S K) := by
  ext z
  rw [spectrum_iff_eval, spectrum_iff_eval, charpoly_swap]

theorem abscissa_swap (hm : 0 < m) (hp : 0 < p) (S : Plant m p) (K : Gain m p) :
    abscissa (Nat.mul_pos hp hm) (closedLoop (swapPlant S) Kᵀ) =
      abscissa (Nat.mul_pos hm hp) (closedLoop S K) := by
  have h := greatest_abscissa (Nat.mul_pos hp hm) (closedLoop (swapPlant S) Kᵀ)
  rw [spectrum_swap] at h
  exact h.unique (greatest_abscissa _ _)

theorem stabilizable_swap_iff (hm : 0 < m) (hp : 0 < p) (S : Plant m p) :
    S ∈ stabilizable m p hm hp ↔ swapPlant S ∈ stabilizable p m hp hm := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨Kᵀ, (abscissa_swap hm hp S K).symm ▸ hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨Kᵀ, ?_⟩
    rw [← abscissa_swap hm hp, transpose_transpose]
    exact hK

theorem transposeModel : TransposeModel := by
  intro m p hm hp
  exact ⟨⟨swapHomeomorph m p, fun _ => rfl, fun _ => rfl⟩, stabilizable_swap_iff hm hp,
    fun S K => ⟨closedLoop_swap S K, charpoly_swap S K, spectrum_swap S K,
      abscissa_swap hm hp S K⟩⟩

theorem Margin.swap {hm : 0 < m} {hp : 0 < p} (h : Margin m p hm hp) : Margin p m hp hm := by
  intro M hM
  obtain ⟨U, ⟨S, hS⟩, ho, hu⟩ := h M hM
  refine ⟨swapPlant '' U, ⟨_, mem_image_of_mem _ hS⟩, (swapHomeomorph m p).isOpenMap U ho, ?_⟩
  rintro _ ⟨A, hA, rfl⟩ K
  simpa only [transpose_transpose] using
    (show abscissa (Nat.mul_pos hp hm) (closedLoop (swapPlant A) (Kᵀ)ᵀ) > M by
      rw [abscissa_swap hm hp]
      exact hu A hA Kᵀ)

theorem Assignment.swap (h : Assignment m p) : Assignment p m := by
  obtain ⟨V, ho, hd, hv⟩ := h
  refine ⟨swapPlant '' V, (swapHomeomorph m p).isOpenMap V ho,
    (swapHomeomorph m p).surjective.denseRange.dense_image continuous_swapPlant hd, ?_⟩
  rintro _ ⟨S, hS, rfl⟩ T hT hn
  obtain ⟨K, hK⟩ := hv S hS T hT (hn.trans (Nat.mul_comm p m))
  exact ⟨Kᵀ, (charpoly_swap S K).trans hK⟩

theorem densityConsequences : DensityConsequences := by
  intro m p hm hp
  constructor
  · rintro ⟨V, ho, hd, hv⟩
    have he : ∀ S ∈ V, ∃ K : Gain m p, (closedLoop S K).charpoly = (X + 1) ^ (m*p) := by
      intro S hS
      exact hv S hS _ (by simpa using (monic_X_add_C (1 : ℝ)).pow (m*p))
        (by simp [natDegree_pow])
    have hs : V ⊆ stabilizable m p hm hp := by
      intro S hS
      obtain ⟨K, hK⟩ := he S hS
      refine ⟨K, ?_⟩
      obtain ⟨z, hz, hz'⟩ := (greatest_abscissa (Nat.mul_pos hm hp) (closedLoop S K)).1
      rw [spectrum_iff_eval, hK, eval₂_pow, eval₂_add, eval₂_X, eval₂_one] at hz
      have hze : z = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hz)
      rw [← hz', hze]
      simp
    exact ⟨hd.mono hs, V, ho, hd, hs, he⟩
  · intro h hd
    obtain ⟨U, hU, ho, hu⟩ := h 1 one_pos
    obtain ⟨S, ⟨K, hK⟩, hS⟩ := hd.exists_mem_open ho hU
    exact (zero_lt_one.trans (hu S hS K)).asymm hK

@[expose] def translateHomeomorph (m p : ℕ) (h : ℝ) : Plant m p ≃ₜ Plant m p where
  toFun := translate h
  invFun := translate (-h)
  left_inv S := by simp [translate]
  right_inv S := by simp [translate]
  continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd

theorem shift_mem_spectrum {S : Plant m p} {K : Gain m p} {z : ℂ}
    (hz : z ∈ complexSpectrum (closedLoop S K)) (t : ℝ) :
    z + t ∈ complexSpectrum (closedLoop (translate t S) K) := by
  have he : (closedLoop (translate t S) K).map Complex.ofReal =
      algebraMap ℂ (Mat ℂ (m*p) (m*p)) (t : ℂ) + (closedLoop S K).map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;>
      simp [closedLoop, translate, Matrix.algebraMap_eq_diagonal, Matrix.smul_one_eq_diagonal,
        Pi.algebraMap_def, hij]
    abel
  rw [complexSpectrum, he, spectrum.add_mem_add_iff]
  exact hz

theorem shiftMargin : ShiftMargin := by
  intro m p hm hp U R hU ho Rpos h M hM
  refine ⟨hU.image _, (translateHomeomorph m p _).isOpenMap U ho, ?_⟩
  rintro _ ⟨S, hS, rfl⟩ K
  obtain ⟨z, hz, hR⟩ := h S hS K
  apply (abscissa_gt _ _ _).mpr
  refine ⟨_, shift_mem_spectrum hz _, ?_⟩
  rw [Complex.add_re, Complex.ofReal_re]
  linarith [Complex.abs_re_le_norm z, neg_le_abs z.re]

end CriticalFeedback
