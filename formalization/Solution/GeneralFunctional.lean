module

public import Solution.ProfileLocus

/-! # The common algebraic exceptional set and a positive real choice -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

theorem codim_eqn {n : ℕ} (S : Set (Fin (n+1) → ℂ))
    (p : MvPolynomial (Fin (n+1)) ℂ) (hp : p ≠ 0)
    (h : ∀ M ∈ S, MvPolynomial.eval M p = 0) : Geometry.ComplexCodim S 1 := by
  right
  rw [Fintype.card_fin,Nat.add_sub_cancel]
  refine ⟨by omega,fun i => ?_⟩
  by_cases hi : Function.Injective i
  · let b := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    refine ⟨MvPolynomial.rename b.symm p,(map_ne_zero_iff _
      (MvPolynomial.rename_injective _ b.symm.injective)).mpr hp,fun M hM => ?_⟩
    rw [MvPolynomial.eval_rename]
    have ht : M ∘ i ∘ b.symm = M := funext fun j => congrArg M (b.apply_symm_apply j)
    rw [Function.comp_assoc,ht,h M hM]
  obtain ⟨j,k,hjk,hne⟩ := Function.not_injective_iff.mp hi
  refine ⟨MvPolynomial.X j-MvPolynomial.X k,
    sub_ne_zero.mpr (fun h' => hne (MvPolynomial.X_injective h')),fun M _ => ?_⟩
  rw [_root_.map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X,Function.comp_apply,
    Function.comp_apply,hjk,sub_self]

abbrev GradeCode (a : ℕ) := Fin (3*d a+1) × Fin (3*d a+1) × Fin (3*d a+1) × Fin (3*d a+1)

@[expose] def readGrade {a : ℕ} (i : GradeCode a) : Grades :=
  ⟨i.1.val,i.2.1.val,i.2.2.1.val,i.2.2.2.val⟩

theorem gradeCode (hg : e.ok a) : ∃ i : GradeCode a, readGrade i = e := by
  obtain ⟨_,_,_⟩ := hg
  exact ⟨(⟨e.b,by omega⟩,⟨e.ℓ,by omega⟩,⟨e.g,by omega⟩,⟨e.j,by omega⟩),rfl⟩

theorem exceptional_all (ha : 1 ≤ a) :
    ∃ p : MvPolynomial (Fin (40*d a+1)) ℂ, p ≠ 0 ∧
      ∀ M : Moments ℂ a, MvPolynomial.eval M p ≠ 0 →
        ∀ e : Grades, e.ok a → Even e.ℓ → M ∉ Exceptional a e := by
  have h (i : GradeCode a) : ∃ p : MvPolynomial (Fin (40*d a+1)) ℂ, p ≠ 0 ∧
      ((readGrade i).ok a → ∀ M ∈ Exceptional a (readGrade i), MvPolynomial.eval M p = 0) := by
    by_cases hg : (readGrade i).ok a
    · obtain ⟨p,hp,hq⟩ := exceptional_polynomial ha hg
      exact ⟨p,hp,fun _ => hq⟩
    exact ⟨1,one_ne_zero,fun hi => (hg hi).elim⟩
  choose p hp he using h
  refine ⟨∏ i, p i,prod_ne_zero_iff.mpr (fun _ _ => hp _),fun M hm e hg _ hM => ?_⟩
  obtain ⟨i,rfl⟩ := gradeCode hg
  rw [_root_.map_prod,prod_ne_zero_iff] at hm
  exact hm i (mem_univ _) (he i hg M hM)

theorem generalFunctional : GeneralFunctional := by
  intro a ha
  refine ⟨fun e hg _ => ?_,exceptional_all ha,?_⟩
  · obtain ⟨p,hp,h⟩ := exceptional_polynomial ha hg
    exact ⟨codim_eqn _ _ hp h,alternant_exists ha hg⟩
  obtain ⟨p,hp,h⟩ := exceptional_all ha
  obtain ⟨M,hM,hpos⟩ := (Degree.real_nonzero hp).exists_mem_open (positive_open a)
    (show {x | Positive a x}.Nonempty from exists_positive a)
  exact ⟨M,hpos,h (Complex.ofReal ∘ M) hM⟩

end CriticalFeedback.Reflection
