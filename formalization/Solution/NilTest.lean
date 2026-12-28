module

public import Solution.DiagonalVariation
public import Solution.TwinIncidence

/-!
# The tangent lower bound forced by a nonzero constant determinant

A nilpotent state map determines the image of the linear term modulo the
testing plane. With the other data held fixed, diagonal variations of the
linear term must be visible in the tangent of the plane.
-/

public section
noncomputable section
open Module Matrix
open scoped ComplexConjugate
namespace CriticalFeedback.Pencil

@[expose] def NilTest {K E F G : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (P Q : E →ₗ[K] F) (R : G →ₗ[K] F) (Y : Submodule K G) : Prop :=
  ∃ M : Module.End K E, IsNilpotent M ∧
    (∀ x, ∃ y ∈ Y, Q x = P (M x) + R y) ∧
    (∀ x, ∀ y ∈ Y, P x + R y = 0 → x = 0)

variable {ι κ σ : Type}

theorem differentiate_test {P Q : L ι κ} {R : L σ κ} {Y : Plane σ}
    {M A : L ι ι} (hm : ∀ x, ∃ y ∈ Y, Q x = P (M x) + R y)
    (hi : ∀ x, ∀ y ∈ Y, P x + R y = 0 → x = 0)
    {D : Diff} (hp : variation P D = 0) (hr : variation R D = 0)
    (hq : variation Q D = P.comp A) (ht : tangent Y D = 0) :
    variation M D = A := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy,he⟩ := hm x
  obtain ⟨z,hz,hf⟩ := hm (dv D x)
  have hp' : dv D (P (M x)) = P (dv D (M x)) :=
    sub_eq_zero.mp (LinearMap.congr_fun hp (M x))
  have hr' : dv D (R y) = R (dv D y) := sub_eq_zero.mp (LinearMap.congr_fun hr y)
  have hq' := LinearMap.congr_fun hq x
  rw [variation_apply,he,dv_add,hp',hr',hf,LinearMap.comp_apply] at hq'
  apply sub_eq_zero.mp
  apply hi _ _ (Y.sub_mem (tangent_zero ht hy) hz)
  rw [variation_apply,map_sub,map_sub,map_sub,← hq']
  abel

variable [Fintype ι] [DecidableEq ι]
@[expose] def diagOp : Space ι →ₗ[ℂ] L ι ι :=
  Matrix.toLin'.toLinearMap.comp (Matrix.diagonalLinearMap ι ℂ ℂ)

theorem diagOp_apply (v x : Space ι) (i : ι) : diagOp v x i = v i * x i :=
  Matrix.mulVec_diagonal v x i

@[expose] def directions (P Q : L ι κ) (R : L σ κ) : Submodule ℂ (Diff × Space ι) where
  carrier := {z | variation P z.1 = 0 ∧ variation R z.1 = 0 ∧
    variation Q z.1 = P.comp (diagOp z.2)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨D,v⟩ ⟨E,w⟩ ⟨h₁,h₂,h₃⟩ ⟨h₄,h₅,h₆⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,map_add,h₁,h₂,h₃,h₄,h₅,h₆,
      add_zero,LinearMap.comp_add,and_self]
  smul_mem' := by
    rintro c ⟨D,v⟩ ⟨h₁,h₂,h₃⟩
    simp only [Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,map_smul,h₁,h₂,h₃,
      smul_zero,LinearMap.comp_smul,and_self]

set_option backward.isDefEq.respectTransparency false in
theorem NilTest.lower [Fintype σ] {P Q : L ι κ} {R : L σ κ} {Y : Plane σ}
    (h : NilTest P Q R Y) (hf : ∀ v, ∃ D, (D,v) ∈ directions P Q R) :
    Fintype.card ι ≤ finrank ℂ (LinearMap.range (tangent Y)) := by
  obtain ⟨M,hn,hm,hi⟩ := h
  let U := directions P Q R
  let f := (tangent Y).rangeRestrict.comp ((LinearMap.fst ℂ Diff (Space ι)).domRestrict U)
  let g := (LinearMap.snd ℂ Diff (Space ι)).domRestrict U
  suffices finrank ℂ (⊤ : Plane ι) ≤ finrank ℂ (LinearMap.range (tangent Y)) by
    simpa only [finrank_top,Space,finrank_pi] using this
  refine count (E := U) (F := LinearMap.range (tangent Y)) (G := Space ι) f g _ ?_ ?_
  · rintro ⟨⟨D,v⟩,hp,hr,hq⟩ ht
    have he : tangent Y D = 0 := congrArg Subtype.val ht
    exact nilpotent_variation (v := v) hn (differentiate_test hm hi hp hr hq he)
  · intro v _
    obtain ⟨D,hD⟩ := hf v
    exact ⟨⟨(D,v),hD⟩,rfl⟩

theorem FreePair.directions_all [Fintype σ] [DecidableEq σ]
    {P Q : Matrix κ ι ℂ} {R : Matrix κ σ ℂ} (h : FreePair P Q R) (v : Space (Twin ι)) :
    ∃ D, (D,v) ∈ directions (paired P) (paired Q) (paired R) := by
  obtain ⟨D,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h 0 (P.toLin'.comp (diagOp (pick false v))) 0
    0 ((P.map conj).toLin'.comp (diagOp (pick true v))) 0
  have hp (b : Bool) (x : Space (Twin ι)) :
      pick b (diagOp v x) = diagOp (pick b v) (pick b x) := by
    funext i
    cases b <;> simp [pick,diagOp_apply]
  refine ⟨D,?_,?_,?_⟩
  · change variation (paired P) D = 0
    rw [paired,variation_blocks,h₁,h₄]
    simp [blocks]
  · change variation (paired R) D = 0
    rw [paired,variation_blocks,h₃,h₆]
    simp [blocks]
  · change variation (paired Q) D = (paired P).comp (diagOp v)
    rw [paired,paired,variation_blocks,h₂,h₅]
    apply LinearMap.ext
    intro x
    apply components <;> simp [hp]

end CriticalFeedback.Pencil

