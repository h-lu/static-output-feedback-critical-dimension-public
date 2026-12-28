module

public import Solution.ReflectedShift

/-! # Initial data for a hypothetical kernel of the reflected graph -/

public section
noncomputable section
open Matrix
namespace CriticalFeedback.Dilation

variable {s : ℕ}
abbrev RFVec (s : ℕ) := Fin s → RF

structure InKernel (A : Mat RF s s) (x y : RFVec s) : Prop where
  first : A *ᵥ x = y
  second : A.map flipHom *ᵥ y = -x

structure Reduced (A : Mat RF (s+1) (s+1)) (x y : RFVec (s+1)) : Prop where
  first : ∀ i : Fin s, (A *ᵥ x) i.succ = y i.succ
  second : ∀ i : Fin s, (A.map flipHom *ᵥ y) i.succ = -x i.succ

@[expose] def NoKernel (A : Mat RF s s) : Prop := ∀ x y, InKernel A x y → x = 0 ∧ y = 0

namespace InKernel
variable {A : Mat RF s s} {x y u v : RFVec s}

theorem scale (h : InKernel A x y) (a : RF) : InKernel A (a • x) (a • y) :=
  ⟨by rw [mulVec_smul,h.first],by rw [mulVec_smul,h.second,smul_neg]⟩

theorem add (h : InKernel A x y) (g : InKernel A u v) : InKernel A (x+u) (y+v) :=
  ⟨by rw [mulVec_add,h.first,g.first],by rw [mulVec_add,h.second,g.second,neg_add]⟩

theorem rotate (h : InKernel A x y) :
    InKernel A (flipHom ∘ y) (-(flipHom ∘ x)) := by
  constructor
  · have he := flip_mulVec (A.map flipHom) y
    rw [flip_twice_matrix,h.second] at he
    rw [← he]
    exact funext fun _ => map_neg _ _
  rw [mulVec_neg,← flip_mulVec,h.first]

end InKernel

variable {A : Mat RF (s+1) (s+1)} {x y u v : RFVec (s+1)}

theorem InKernel.reduced (h : InKernel A x y) : Reduced A x y :=
  ⟨fun _ => congrFun h.first _,fun _ => congrFun h.second _⟩

theorem InKernel.normalize (h : InKernel A x y) (hne : x 0 ≠ 0 ∨ y 0 ≠ 0) :
    ∃ u v, InKernel A u v ∧ u 0 = 1 ∧ v 0 = 0 := by
  have hn := norm_pair_ne hne
  refine ⟨_,_,((h.scale (flipHom (x 0))).add (h.rotate.scale (y 0))).scale
    (x 0 * flipHom (x 0) + y 0 * flipHom (y 0))⁻¹,?_,?_⟩
  · simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Function.comp_apply]
    rw [mul_comm (flipHom (x 0)),inv_mul_cancel₀ hn]
  simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,Function.comp_apply]
  ring

theorem Reduced.sub (h : Reduced A x y) (g : Reduced A u v) : Reduced A (x-u) (y-v) := by
  constructor
  · intro i
    rw [mulVec_sub,Pi.sub_apply,Pi.sub_apply,h.first,g.first]
  intro i
  rw [mulVec_sub,Pi.sub_apply,Pi.sub_apply,h.second,g.second,neg_sub_neg,neg_sub]

theorem corner_mulVec {x : RFVec (s+1)} (hx : x 0 = 0) (A : Mat RF (s+1) (s+1)) (i : Fin s) :
    (lowerCorner A *ᵥ (x ∘ Fin.succ)) i = (A *ᵥ x) i.succ := by
  simp only [mulVec,dotProduct,Fin.sum_univ_succ,hx,mul_zero,zero_add]
  rfl

theorem Reduced.trivial (h : Reduced A x y) (ht : NoKernel (lowerCorner A))
    (hx : x 0 = 0) (hy : y 0 = 0) : x = 0 ∧ y = 0 := by
  have he : InKernel (lowerCorner A) (x ∘ Fin.succ) (y ∘ Fin.succ) :=
    ⟨funext fun i => (corner_mulVec hx _ i).trans (h.first i),
      funext fun i => (corner_mulVec hy _ i).trans (h.second i)⟩
  obtain ⟨ha,hb⟩ := ht _ _ he
  exact ⟨funext (Fin.cases hx (fun i => congrFun ha i)),funext (Fin.cases hy (fun i => congrFun hb i))⟩

theorem Reduced.multiple (h : Reduced A u v) (g : InKernel A x y) (ht : NoKernel (lowerCorner A))
    (hx : x 0 = 1) (hy : y 0 = 0) (hv : v 0 = 0) :
    u = u 0 • x ∧ v = u 0 • y := by
  obtain ⟨ha,hb⟩ := (h.sub (g.scale (u 0)).reduced).trivial ht
    (by simp [hx]) (by simp [hy,hv])
  exact ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩

end CriticalFeedback.Dilation
