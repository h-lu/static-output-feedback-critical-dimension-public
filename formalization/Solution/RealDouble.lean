module

public import Solution.TwinIncidence
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complexification of a real subspace of complex coordinate space

We use the two coordinates x + i y and conjugate(x - i y).
The real structure interchanges the two direct summands.
-/

public section
noncomputable section
open Matrix Module Complex
open scoped ComplexConjugate

namespace CriticalFeedback.Pencil
variable {ι κ : Type}

abbrev RealPlane (ι : Type) := Submodule ℝ (Space ι)
abbrev RealMap (ι κ : Type) := Space ι →ₗ[ℝ] Space κ

theorem real_dim (E : Type) [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] : finrank ℝ E = 2 * finrank ℂ E := by
  rw [← finrank_mul_finrank ℝ ℂ E,finrank_real_complex]

theorem space_dim [Fintype ι] : finrank ℝ (Space ι) = 2 * Fintype.card ι :=
  (real_dim _).trans (congrArg (2 * ·) (finrank_pi ℂ))

@[expose] def dup (x y : Space ι) : Space (Twin ι) :=
  Sum.elim (x + I • y) (conj ∘ (x - I • y))

@[simp] theorem dup_zero : dup (ι := ι) 0 0 = 0 := by
  funext i
  cases i <;> simp [dup]

theorem dup_add (x y u v : Space ι) : dup (x + u) (y + v) = dup x y + dup u v := by
  funext i
  cases i <;> simp [dup] <;> ring

theorem dup_real (a : ℝ) (x y : Space ι) : dup (a • x) (a • y) = a • dup x y := by
  funext i
  cases i <;> simp [dup,Complex.real_smul] <;> ring

theorem dup_smul (a : ℂ) (x y : Space ι) :
    a • dup x y = dup (a.re • x - a.im • y) (a.im • x + a.re • y) := by
  funext i
  cases i <;> simp [dup,Complex.real_smul]
  · linear_combination (x _ + I * y _) * (Complex.re_add_im a).symm +
      (y _ * a.im) * Complex.I_sq
  · linear_combination (conj (x _) + I * conj (y _)) * (Complex.re_add_im a).symm +
      (conj (y _) * a.im) * Complex.I_sq

theorem dup_inj {x y u v : Space ι} (h : dup x y = dup u v) : x = u ∧ y = v := by
  have hl (j) : x j + I * y j = u j + I * v j := congrFun h (.inl j)
  have hr (j) : x j - I * y j = u j - I * v j :=
    (starRingEnd ℂ).injective (congrFun h (.inr j))
  constructor
  · funext j
    linear_combination (hl j + hr j) / 2
  · funext j
    apply mul_left_cancel₀ I_ne_zero
    linear_combination (hl j - hr j) / 2

@[expose] def dupLin : (Space ι × Space ι) →ₗ[ℝ] Space (Twin ι) where
  toFun z := dup z.1 z.2
  map_add' _ _ := dup_add _ _ _ _
  map_smul' _ _ := dup_real _ _ _

theorem dupLin_inj : Function.Injective (dupLin (ι := ι)) :=
  fun _ _ h => Prod.ext (dup_inj h).1 (dup_inj h).2

theorem dupLin_surj [Fintype ι] : Function.Surjective (dupLin (ι := ι)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp dupLin_inj
  rw [finrank_prod,space_dim,space_dim,Fintype.card_sum,mul_add]

theorem dup_surj [Fintype ι] (z : Space (Twin ι)) : ∃ x y, dup x y = z := by
  obtain ⟨⟨x,y⟩,h⟩ := dupLin_surj z
  exact ⟨x,y,h⟩

@[expose] def doubled (U : RealPlane ι) : Plane (Twin ι) where
  carrier := {z | ∃ x ∈ U, ∃ y ∈ U, dup x y = z}
  add_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,U.add_mem hx hu,_,U.add_mem hy hv,dup_add _ _ _ _⟩
  zero_mem' := ⟨_,U.zero_mem,_,U.zero_mem,dup_zero⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,U.sub_mem (U.smul_mem a.re hx) (U.smul_mem a.im hy),
      _,U.add_mem (U.smul_mem a.im hx) (U.smul_mem a.re hy),(dup_smul _ _ _).symm⟩

theorem doubled_dim [Fintype ι] (U : RealPlane ι) :
    finrank ℂ (doubled U) = finrank ℝ U := by
  let f : U × U →ₗ[ℝ] doubled U :=
    (dupLin.comp (U.subtype.prodMap U.subtype)).codRestrict ((doubled U).restrictScalars ℝ)
      (fun z : U × U => ⟨_,z.1.property,_,z.2.property,rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have he : dup a.1.val a.2.val = dup b.1.val b.2.val := congrArg Subtype.val h
      exact Prod.ext (Subtype.ext (dup_inj he).1) (Subtype.ext (dup_inj he).2)
    · rintro ⟨_,x,hx,y,hy,rfl⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  have he := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [finrank_prod,real_dim (doubled U)] at he
  omega

end CriticalFeedback.Pencil

