module

public import Solution.ReflectedPair

/-! # The shift obstruction using only the finite block

The shifted second vector determines the new first vector also at the
last index. The other indices satisfy the untruncated shift rule. Thus
the reduced equations and the first two coordinates suffice.
-/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
open Bridge

variable {s : ℕ} {b : ℕ → RF}

@[expose] def down (x : RFVec s) : RFVec s := (shift s)ᵀ *ᵥ x

theorem down_zero (x : RFVec (s+1)) : down x 0 = 0 := by
  simp [down,mulVec,dotProduct,shift]

theorem down_succ (x : RFVec (s+1)) (i : Fin s) : down x i.succ = x i.castSucc := by
  rw [down,mulVec,dotProduct,sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [shift]
  intro j _ hj
  rw [transpose_apply,shift,of_apply,ite_eq_right (by
    intro h; apply hj; apply Fin.ext; rw [Fin.val_castSucc];rw [Fin.val_succ] at h;omega),zero_mul]

theorem step_vec (b : ℕ → RF) (x : RFVec (s+1)) (i : Fin s) :
    let A := reflectedMatrix (s+1) b
    (A *ᵥ x) i.succ + (A.map flipHom *ᵥ down x) i.castSucc = t * x i.castSucc := by
  intro A
  rw [down,mulVec_mulVec]
  calc
    _ = ((t • (1 : Mat RF (s+1) (s+1))) *ᵥ x) i.castSucc := by
      simp only [mulVec,dotProduct,← sum_add_distrib,Matrix.smul_apply,smul_eq_mul]
      exact sum_congr rfl fun j _ => by rw [← add_mul,show A _ j + _ = _ from reflect_step b i j]
    _ = _ := by rw [smul_mulVec,one_mulVec];rfl

theorem shifted_reduced {x y : RFVec (s+1)} (h : InKernel (reflectedMatrix (s+1) b) x y)
    (hy : y 0 = 0) :
    let u := -((reflectedMatrix (s+1) b).map flipHom *ᵥ down x)
    Reduced (reflectedMatrix (s+1) b) u (down x) ∧
      ∀ i : Fin s, u i.castSucc = y i.succ - t * x i.castSucc := by
  let A := reflectedMatrix (s+1) b
  let u := -(A.map flipHom *ᵥ down x)
  have hu (i : Fin s) : u i.castSucc = y i.succ - t*x i.castSucc := by
    have he := step_vec b x i
    dsimp only at he
    rw [h.first] at he
    change -(_ : RF) = _
    rw [← he]
    abel
  have hd : down u = y - t • down x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [hy,down_zero]
    | succ i => simp only [down_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hu]
  refine ⟨⟨?_,fun i => (neg_neg _).symm⟩,hu⟩
  intro i
  have he := step_vec b u i
  dsimp only at he
  rw [hd,mulVec_sub,h.second,mulVec_smul,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at he
  change (A *ᵥ u) _ = _
  rw [down_succ]
  change (A *ᵥ u) _ + (-_ - t * _) = t * -_ at he
  linear_combination he

theorem reflected_trivial (b : ℕ → RF) (s : ℕ) : NoKernel (reflectedMatrix s b) := by
  induction s generalizing b with
  | zero =>
    intro x y _
    exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ s ih =>
    have ht : NoKernel (lowerCorner (reflectedMatrix (s+1) b)) := by
      rw [reflect_corner];exact ih _
    intro x y h
    by_cases he : x 0 = 0 ∧ y 0 = 0
    · exact h.reduced.trivial ht he.1 he.2
    obtain ⟨z,w,hz,hz₀,hw₀⟩ := h.normalize (by tauto)
    exfalso
    cases s with
    | zero =>
      have hw : w = 0 := funext fun i => by rw [show i = 0 by omega,hw₀];rfl
      have hh := hz.second
      rw [hw,mulVec_zero] at hh
      have := congrFun hh 0
      simp [hz₀] at this
    | succ s =>
      let u := -((reflectedMatrix (s+1+1) b).map flipHom *ᵥ down z)
      obtain ⟨hu,hv⟩ := shifted_reduced hz hw₀
      have hd : down z = u 0 • w := (hu.multiple hz ht hz₀ hw₀ (down_zero z)).2
      let i : Fin (s+1) := 0
      have hi : i.castSucc = 0 := rfl
      have hs : u i.castSucc = w i.succ - t*z i.castSucc := hv i
      rw [hi,hz₀,mul_one] at hs
      have hm := congrFun hd i.succ
      rw [down_succ,hi,hz₀,Pi.smul_apply,smul_eq_mul,eq_add_of_sub_eq' hs.symm] at hm
      apply cover_nonsquare (2 * u 0 + t)
      linear_combination -4 * hm

theorem shiftObstruction : ShiftObstruction := by
  intro s b A
  have ht : NoKernel A := reflected_trivial b s
  rw [flip_as_hom]
  refine ⟨?_,fun _ _ hx hy => ht _ _ ⟨hx,hy⟩⟩
  intro he
  obtain ⟨x,hx,h⟩ := exists_mulVec_eq_zero_iff.mpr he
  rw [add_mulVec,one_mulVec,← mulVec_mulVec] at h
  exact hx (ht x (A *ᵥ x) ⟨rfl,eq_neg_of_add_eq_zero_right h⟩).1

end CriticalFeedback.Dilation
