module

public import Solution.SmallGraphs

/-! # The two adjacent pivot coordinates of a one-dimensional graph -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
variable {d : Size} {l : Block} {q c : ℝ} {G : Graph} {m k : ℕ}

theorem next_perm (hk : k < m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, (σ i).val =
      if i.val < k then i.val else if i.val = k then m-1 else i.val-1 := by
  let f : Fin m → Fin m := fun i => ⟨if i.val < k then i.val else if i.val = k then m-1 else i.val-1,
    by split_ifs <;> omega⟩
  have hi : Function.Injective f := by
    intro i j h
    have he := congrArg Fin.val h
    simp only [f] at he
    split_ifs at he <;> omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun _ => rfl⟩

theorem next_entry (hl : l.ok d) (hr : l.r = 1) (hq : q ≠ 0) (c : ℝ) (G : Graph)
    (i j k : Fin d.m) (hk : k.val =
      if i.val < l.i then i.val else if i.val = l.i then d.m-1 else i.val-1) :
    graphFrame d l q c G (prefixIndex d.room (l.i+1) i) j =
      (if i.val = l.i then sg l.i * G.b 0 else 1) * (1 : Mat RF d.m d.m) k j := by
  have := d.room
  have ht := hl.bounds
  unfold Block.ok at hl
  simp only [graphFrame,of_apply,Matrix.one_apply,Fin.ext_iff,hk,prefixIndex,sg]
  by_cases he : i.val = l.i
  · simp only [he,lt_self_iff_false,↓reduceIte,Nat.lt_succ_self,ite_eq_left (show l.i < d.N by omega)]
    by_cases hj : d.m-1 = j.val
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left hj,anti,
        ite_eq_left (by omega),Nat.sub_self,twist_zero hq,hj,Nat.sub_self,zero_add,mul_one]
    split_ifs <;> first | omega | simp
  simp only [ite_eq_right he,one_mul]
  split_ifs <;> first | omega | rfl

theorem next_minor (hl : l.ok d) (hr : l.r = 1) (hq : q ≠ 0) (c : ℝ) (G : Graph) :
    ∃ a : ℝ, a ≠ 0 ∧
      ((graphFrame d l q c G).submatrix (prefixIndex d.room (l.i+1)) id).det =
        algebraMap ℝ RF a * G.b 0 := by
  have hi : l.i < d.m := by have := hl.bounds;omega
  let k : Fin d.m := ⟨l.i,hi⟩
  obtain ⟨σ,hσ⟩ := next_perm hi
  let v (i : Fin d.m) := if i.val = l.i then sg l.i * G.b 0 else (1 : RF)
  let A := (1 : Mat RF d.m d.m).submatrix σ id
  have he : (graphFrame d l q c G).submatrix (prefixIndex d.room (l.i+1)) id =
      Matrix.of fun i j => v i * A i j := Matrix.ext fun i j =>
        next_entry hl hr hq c G i j _ (hσ i)
  have hp : ∏ i, v i = sg l.i * G.b 0 := by
    rw [prod_eq_single_of_mem k (mem_univ _)]
    · simp [v,k]
    intro i _ hik
    exact ite_eq_right (fun he => hik (Fin.ext he))
  refine ⟨sign l.i * (((Equiv.Perm.sign σ : ℤˣ) : ℤ):ℝ),
    mul_ne_zero (by simp [sign]) (sign_cast_ne_zero σ),?_⟩
  rw [he,det_mul_column,hp,show A = _ from rfl,det_permute,det_one,mul_one,map_mul,map_intCast,
    sg,mul_right_comm]

end CriticalFeedback.Dilation
