module

public import Solution.MixedVector
public import Solution.NilTest

/-!
# Scaling a summand in the complexified plane

The auxiliary plane may be scaled over ℂ. This preserves the nilpotent
relation by similarity, and allows two nonzero coordinates of the vector
of minimal support to coincide.
-/

public section
noncomputable section
open Matrix Module
namespace CriticalFeedback.Pencil
variable {ι κ σ : Type}

@[expose] def rescale (c : ℂ) (hc : c ≠ 0) : Space (Twin ι) ≃ₗ[ℂ] Space (Twin ι) where
  toFun x := Sum.elim (pick false x) (c • pick true x)
  invFun x := Sum.elim (pick false x) (c⁻¹ • pick true x)
  map_add' := by intro x y; funext i; cases i <;> simp [smul_add]
  map_smul' := by
    intro a x
    funext i
    cases i <;> simp [pick,mul_left_comm]
  left_inv := by intro x; funext i; cases i <;> simp [pick,hc]
  right_inv := by intro x; funext i; cases i <;> simp [pick,hc]

theorem rescale_paired [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℂ)
    (c : ℂ) (hc : c ≠ 0) (x : Space (Twin ι)) :
    paired A (rescale c hc x) = rescale c hc (paired A x) := by
  have hl {τ} (z : Space (Twin τ)) : pick false (rescale c hc z) = pick false z := rfl
  have hr {τ} (z : Space (Twin τ)) : pick true (rescale c hc z) = c • pick true z := rfl
  apply components <;> simp [paired,hl,hr]

theorem NilTest.rescaled [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {P Q : Matrix κ ι ℂ} {R : Matrix κ σ ℂ} {Y : Plane (Twin σ)}
    (h : NilTest (paired P) (paired Q) (paired R) Y) (c : ℂ) (hc : c ≠ 0) :
    NilTest (paired P) (paired Q) (paired R) (Y.map (rescale c hc).toLinearMap) := by
  obtain ⟨M,hn,hm,hi⟩ := h
  let e := rescale (ι := ι) c hc
  refine ⟨_,hn.map (e.conjAlgEquiv ℂ),?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,hy,he⟩ := hm x
    refine ⟨rescale c hc y,⟨y,hy,rfl⟩,?_⟩
    rw [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    unfold e
    rw [rescale_paired,rescale_paired,rescale_paired,he,map_add]
  · rintro x _ ⟨y,hy,rfl⟩ he
    obtain ⟨x,rfl⟩ := e.surjective x
    change paired P (rescale c hc x) + paired R (rescale c hc y) = 0 at he
    rw [rescale_paired,rescale_paired,← map_add,map_eq_zero_iff _ (rescale c hc).injective] at he
    rw [hi _ _ hy he,map_zero]

theorem mixed_not_surjective [Fintype σ] {Y : Plane (Twin σ)}
    (h : ¬ Y ≤ Y.comap leftPart) : ∃ c : ℂ, ∃ hc : c ≠ 0,
      ¬ Function.Surjective (tangent (Y.map (rescale c hc).toLinearMap)) := by
  obtain ⟨x,hx,⟨i,hi⟩,⟨j,hj⟩,hmin⟩ := mixed_vector h
  let c := x (.inl i) / x (.inr j)
  have hc : c ≠ 0 := div_ne_zero hi hj
  have hce : c * x (.inr j) = x (.inl i) := div_mul_cancel₀ _ hj
  let e := rescale (ι := σ) c hc
  let W := Y.map e.toLinearMap
  refine ⟨c,hc,?_⟩
  intro hs
  obtain ⟨D,hd⟩ := hs (restrict W W leftPart)
  have hw : e x ∈ W := ⟨x,hx,rfl⟩
  have ht : dv D (e x) - leftPart (e x) ∈ W :=
    (Submodule.Quotient.eq W).mp (LinearMap.congr_fun hd ⟨e x,hw⟩)
  obtain ⟨z,hz,he⟩ := ht
  have hl (k : σ) : z (.inl k) = D (x (.inl k)) - x (.inl k) :=
    congrFun he (.inl k)
  have hr (k : σ) : c * z (.inr k) = D (c * x (.inr k)) := by
    have hu : c * z (.inr k) = D (c * x (.inr k)) - 0 := congrFun he (.inr k)
    rwa [sub_zero] at hu
  obtain ⟨a,rfl⟩ := hmin z hz (by
    rintro (k|k) hk
    · rw [hl,hk,map_zero,sub_zero]
    · apply (mul_eq_zero.mp _).resolve_left hc
      rw [hr,hk,mul_zero,map_zero])
  have hi' := hl i
  have hj' := hr j
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm,hce] at hj'
  rw [Pi.smul_apply,smul_eq_mul,hj'] at hi'
  exact hi (by linear_combination hi')

end CriticalFeedback.Pencil

