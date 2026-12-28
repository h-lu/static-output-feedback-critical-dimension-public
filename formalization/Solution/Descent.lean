module

public import Solution.Minors
public import Support.Positive

/-!
# Compact sections and real descent

A conjugation-invariant plane has a real basis because a chart normalized
on real coordinate rows is unique. We count fixed points on the finite set
of solutions in the Grassmannian, so no choice of frame contributes a
multiplicity to the parity argument.
-/

public section
noncomputable section
open Matrix Topology
open scoped Classical

namespace CriticalFeedback
variable {F G : Type} {m N k : ℕ}

section Maps
variable [Field F] [Field G]

theorem Frame.map {Y : Mat F N m} (hy : Frame Y) (f : F →+* G) : Frame (Y.map f) := by
  obtain ⟨r, hr⟩ := hy.minor_ne_zero
  refine frame_of_submatrix (r := r) ?_
  rw [submatrix_map, det_map_ring]
  exact (map_ne_zero_iff f f.injective).mpr hr

theorem map_span_eq {Y Z : Mat F N m} (hz : Frame Z) (h : spanCols Y = spanCols Z)
    (f : F →+* G) : spanCols (Y.map f) = spanCols (Z.map f) := by
  obtain ⟨D, hd, rfl⟩ := (change_basis hz).mp h
  rw [Matrix.map_mul, spanCols_mul]
  rw [det_map_ring]
  exact (map_ne_zero_iff f f.injective).mpr hd

end Maps

theorem odd_involution_fixed {α : Type} [Fintype α] (ho : Odd (Fintype.card α))
    {g : α → α} (h : Function.Involutive g) : ∃ a, g a = a := by
  by_contra! hn
  have hp := Finset.prod_involution (s := Finset.univ) (f := fun _ : α => (-1 : ℤ))
    (fun a _ => g a) (by simp) (fun a _ _ => hn a) (fun _ _ => Finset.mem_univ _)
    (fun a _ => h a)
  simp [Finset.prod_const, ho.neg_one_pow] at hp

namespace Degree

section Compact
variable [RCLike F]

theorem continuous_plucker (I : Pivot m N) :
    Continuous (fun Y : Mat F N m => plucker Y I) :=
  (continuous_id.matrix_submatrix _ _).matrix_det

theorem continuous_equations :
    Continuous (fun x : Forms F m N k × Mat F N m => equations x.1 x.2) :=
  continuous_pi fun i => continuous_finsetSum _ fun I _ =>
    ((continuous_apply_apply i I).comp continuous_fst).mul
      ((continuous_plucker I).comp continuous_snd)

theorem nonempty_sections_iff (H : Forms F m N k) :
    (sections H).Nonempty ↔ ∃ Y ∈ orthFrames F m N, equations H Y = 0 := by
  constructor
  · rintro ⟨W, Y, hy, _, he⟩
    obtain ⟨D, _, hd⟩ := normalize_frame hy
    exact ⟨_, hd, by rw [equations_mul, he, smul_zero]⟩
  · rintro ⟨Y, hy, he⟩
    exact ⟨⟨spanCols Y, orthFrame_frame hy⟩, Y, orthFrame_frame hy, rfl, he⟩

theorem closed_sections : IsClosed {H : Forms F m N k | (sections H).Nonempty} := by
  let A := Forms F m N k
  let B := ↥(orthFrames F m N)
  let Z : Set (A × B) := {x | equations x.1 x.2.val = 0}
  have : CompactSpace B := isCompact_iff_compactSpace.mp compact_orthFrames
  have hc : IsClosed Z := isClosed_eq
    (continuous_equations.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    continuous_const
  have he : {H : Forms F m N k | (sections H).Nonempty} = Prod.fst '' Z := by
    ext H
    simp only [Set.mem_ofPred_eq, nonempty_sections_iff, Set.mem_image]
    constructor
    · rintro ⟨Y, hy, hY⟩
      exact ⟨⟨_, ⟨Y, hy⟩⟩, hY, rfl⟩
    · rintro ⟨⟨H, Y⟩, hY, rfl⟩
      exact ⟨Y.val, Y.property, hY⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

end Compact

theorem complexPlaneTopology : ComplexPlaneTopology := by
  intro m N _ _
  refine ⟨compact_orthProjectors, compact_orthFrames, fun W =>
    ⟨orthProjector_exists W, orthFrame_exists W⟩, fun _ hy =>
      ⟨orthFrame_frame hy, (orthProjector_of_basis hy).2⟩, quotient_orthProjectors,
    fun _ => closed_sections⟩

theorem equations_map [Field F] [Field G] (H : Forms F m N k) (Y : Mat F N m)
    (f : F →+* G) (j : Fin k) :
    equations (fun i I => f (H i I)) (Y.map f) j = f (equations H Y j) := by
  simp only [equations, plucker, submatrix_map, det_map_ring, map_sum, map_mul]

theorem map_star_ofReal (Z : Mat ℝ N m) :
    (Z.map Complex.ofReal).map star = Z.map Complex.ofReal := by
  ext i j
  simp

theorem real_basis_iff {Y : Mat ℂ N m} (h : Frame Y) :
    spanCols (Y.map star) = spanCols Y ↔
      ∃ Z : Mat ℝ N m, Frame Z ∧ spanCols (Z.map Complex.ofReal) = spanCols Y := by
  constructor
  · intro he
    obtain ⟨r, hr⟩ := h.minor_ne_zero
    let X := normalizedBasis Y r
    have hx : X.submatrix r id = 1 := normalizedBasis_rows hr
    have hx' : (X.map star).submatrix r id = 1 := by
      rw [submatrix_map, hx, Matrix.map_one star (star_zero ℂ) (star_one ℂ)]
    have heq : X.map star = X := by
      apply normalizedBasis_unique hx' hx
      exact (map_span_eq h (normalizedBasis_span hr) (starRingEnd ℂ)).trans
        (he.trans (normalizedBasis_span hr).symm)
    let Z := X.map Complex.re
    have hz : Z.map Complex.ofReal = X := by
      ext i j
      exact Complex.conj_eq_iff_re.mp (congrArg (fun A => A i j) heq)
    have hz' : Z.submatrix r id = 1 := by
      apply Matrix.map_injective Complex.ofReal_injective
      dsimp only
      rw [← submatrix_map, hz, hx, Matrix.map_one _ (by simp) (by simp)]
    exact ⟨Z, frame_of_submatrix (r := r) (by rw [hz', det_one]; exact one_ne_zero),
      by rw [hz]; exact normalizedBasis_span hr⟩
  · rintro ⟨Z, _, hz⟩
    have he := map_span_eq h hz (starRingEnd ℂ)
    change spanCols ((Z.map Complex.ofReal).map star) = spanCols (Y.map star) at he
    rw [map_star_ofReal] at he
    exact he.symm.trans hz

theorem equations_star (H : Forms ℝ m N k) (Y : Mat ℂ N m)
    (h : equations (complexForms H) Y = 0) : equations (complexForms H) (Y.map star) = 0 := by
  funext i
  have he := equations_map (complexForms H) Y (starRingEnd ℂ) i
  rw [h, Pi.zero_apply, map_zero] at he
  have hh : (fun j I => starRingEnd ℂ (complexForms H j I)) = complexForms H := by
    funext j I
    simp [complexForms]
  rw [hh] at he
  exact he

theorem equations_ofReal (H : Forms ℝ m N k) (Y : Mat ℝ N m) :
    equations (complexForms H) (Y.map Complex.ofReal) = 0 ↔ equations H Y = 0 := by
  have he (i : Fin k) : equations (complexForms H) (Y.map Complex.ofReal) i =
      Complex.ofReal (equations H Y i) := equations_map _ _ Complex.ofRealHom _
  simp only [funext_iff, Pi.zero_apply, he, Complex.ofReal_eq_zero]

theorem odd_sections (H : Forms ℝ m N k)
    (hf : (sections (complexForms H)).Finite) (ho : Odd (sections (complexForms H)).ncard) :
    (sections H).Nonempty := by
  let A := ↥(sections (complexForms H))
  have : Fintype A := hf.fintype
  have hr : ∀ W : A, ∃ Y : Mat ℂ N m, Frame Y ∧ spanCols Y = W.val.val ∧
      equations (complexForms H) Y = 0 := fun W => W.property
  choose Y hY he h0 using hr
  have hc (W : A) : Frame ((Y W).map star) := (hY W).map (starRingEnd ℂ)
  let g : A → A := fun W =>
    ⟨⟨_, hc W⟩, _, hc W, rfl, equations_star H _ (h0 W)⟩
  have hi : Function.Involutive g := by
    intro W
    apply Subtype.ext
    apply Subtype.ext
    have hs := map_span_eq (hc W) (he (g W)) (starRingEnd ℂ)
    have hd : ((Y W).map star).map star = Y W := by ext i j; simp
    exact hs.trans ((congrArg spanCols hd).trans (he W))
  obtain ⟨W, hw⟩ := odd_involution_fixed (by rw [← Nat.card_eq_fintype_card]; exact ho) hi
  have hs : spanCols ((Y W).map star) = spanCols (Y W) :=
    (congrArg (fun U : A => U.val.val) hw).trans (he W).symm
  obtain ⟨Z, hz, hez⟩ := (real_basis_iff (hY W)).mp hs
  exact ⟨⟨_, hz⟩, Z, hz, rfl, (equations_ofReal H Z).mp
    ((equations_equiv _ (hY W) hez).mpr (h0 W))⟩

theorem realDescent : RealDescent := by
  intro m N _ _
  exact ⟨fun _ => real_basis_iff, fun _ H => ⟨equations_star H, odd_sections H⟩⟩

end Degree
end CriticalFeedback
