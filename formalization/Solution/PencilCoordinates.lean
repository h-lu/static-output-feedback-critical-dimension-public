module

public import Solution.PencilTest

/-!
# Coordinates of an ordinary state-space plant

Choose the first m ambient coordinates as a section of R modulo the
linear coefficient. The remaining p coordinates lie in the kernel of
that quotient. This choice precedes the choice of a testing plane.
-/

public section
noncomputable section
open Matrix Module
namespace CriticalFeedback.Pencil

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {m p : ℕ} {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]

structure Coordinates (P Q : E →ₗ[ℝ] F) (R : G →ₗ[ℝ] F) (S : Plant m p)
    (K : Vec (m*p) ≃ₗ[ℝ] E) (U : Vec m →ₗ[ℝ] G) (V : Vec p →ₗ[ℝ] G) : Prop where
  split : ∀ y z, U y + V z = 0 → y = 0 ∧ z = 0
  state : ∀ x, P (K x) = Q (K (-S.1.toLin' x)) + R (U (-S.2.2.toLin' x))
  input : ∀ u, R (V u) = Q (K (-S.2.1.toLin' u))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {P Q : E →ₗ[ℝ] F} {R : G →ₗ[ℝ] F}

theorem Good.coordinates (h : Good m P Q R) (he : finrank ℝ E = m*p)
    (hf : finrank ℝ F = m*p + m) (hg : finrank ℝ G = m+p) :
    ∃ (S : Plant m p) (K : Vec (m*p) ≃ₗ[ℝ] E) (U : Vec m →ₗ[ℝ] G)
      (V : Vec p →ₗ[ℝ] G), Coordinates P Q R S K U V := by
  let K := LinearEquiv.ofFinrankEq (R := ℝ) (Vec (m*p)) E (by simp [Vec,he])
  let T := Q.comp K.toLinearMap
  have ht : Function.Injective T := h.inj.comp K.injective
  have hs : Function.Surjective (T.coprod R) := by
    intro w
    obtain ⟨⟨x,y⟩,heq⟩ := h.surj w
    exact ⟨(K.symm x,y),by simpa [T] using heq⟩
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (F ⧸ LinearMap.range T) (Vec m)
    (by rw [Submodule.finrank_quotient,hf,LinearMap.finrank_range_of_inj ht];simp [Vec])
  let π := e.toLinearMap.comp (LinearMap.range T).mkQ
  have hz (w : F) : π w = 0 ↔ w ∈ LinearMap.range T := by
    rw [show π w = e ((LinearMap.range T).mkQ w) from rfl,map_eq_zero_iff _ e.injective]
    exact Submodule.Quotient.mk_eq_zero _
  let D := π.comp R
  have hd : Function.Surjective D := by
    intro y
    obtain ⟨w,rfl⟩ := e.surjective y
    obtain ⟨w,rfl⟩ := (LinearMap.range T).mkQ_surjective w
    obtain ⟨⟨x,z⟩,rfl⟩ := hs w
    refine ⟨z,?_⟩
    change π (R z) = π (T x + R z)
    rw [map_add,(hz _).mpr (LinearMap.mem_range_self T x),zero_add]
  obtain ⟨U,hu⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  have hu' (x : Vec m) : D (U x) = x := LinearMap.congr_fun hu x
  have hk : finrank ℝ (LinearMap.ker D) = p := by
    have hh := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd,finrank_top,hg] at hh
    simpa [Vec] using hh
  let L := LinearEquiv.ofFinrankEq (R := ℝ) (Vec p) (LinearMap.ker D) (by simp [hk,Vec])
  let V := (LinearMap.ker D).subtype.comp L.toLinearMap
  have hv (y : Vec p) : D (V y) = 0 := (L y).property
  obtain ⟨d,hd'⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ht)
  have hrec (w : F) (hw : π w = 0) : T (d w) = w := by
    obtain ⟨x,rfl⟩ := (hz _).mp hw
    rw [show d (T x) = x from LinearMap.congr_fun hd' x]
  let H := P.comp K.toLinearMap
  let C := π.comp H
  let A := d.comp (H - R.comp (U.comp C))
  let B := d.comp (R.comp V)
  refine ⟨(-LinearMap.toMatrix' A,-LinearMap.toMatrix' B,-LinearMap.toMatrix' C),K,U,V,
    ?_,?_,?_⟩
  · intro y z hz'
    have hy := congrArg D hz'
    rw [map_add,hu',hv,add_zero,map_zero] at hy
    rw [hy,map_zero,zero_add] at hz'
    have hi : Function.Injective V := (LinearMap.ker D).subtype_injective.comp L.injective
    exact ⟨hy,hi (hz'.trans (map_zero V).symm)⟩
  · intro x
    simp only [map_neg,Matrix.toLin'_toMatrix',LinearMap.neg_apply,neg_neg]
    change H x = T (d (H x - R (U (C x)))) + R (U (C x))
    rw [hrec,sub_add_cancel]
    rw [map_sub,show π (R (U (C x))) = π (H x) from hu' _,sub_self]
  · intro u
    simp only [map_neg,Matrix.toLin'_toMatrix',LinearMap.neg_apply,neg_neg]
    exact (hrec _ (hv u)).symm

end CriticalFeedback.Pencil

