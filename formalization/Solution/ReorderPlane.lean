module

public import Solution.Nullity
public import Solution.NormalizeCofactor

/-! # Reordering an upper and a lower shift as two upper shifts -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation

abbrev TwinFrame (s : ℕ) := Mat RF (s+s) s
variable {s : ℕ}

@[expose] def repack (U : TwinFrame s) : TwinFrame s :=
  stack (lower U) ((upper U).submatrix Fin.rev id)

@[expose] def unpack (Z : TwinFrame s) : TwinFrame s :=
  stack ((lower Z).submatrix Fin.rev id) (upper Z)

theorem unpack_pack (U : TwinFrame s) : unpack (repack U) = U := by
  simp [repack,unpack,submatrix_submatrix,Function.comp_def]
  exact stack_upper_lower U

theorem submatrix_cols (M : Mat RF s s) (D : Mat RF s s) :
    (M*D).submatrix Fin.rev id = M.submatrix Fin.rev id * D := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]

theorem repack_mul (U : TwinFrame s) (D : Mat RF s s) : repack (U * D) = repack U * D := by
  simp only [repack,lower_mul,upper_mul,submatrix_cols,stack_mul]

theorem unpack_mul (U : TwinFrame s) (D : Mat RF s s) : unpack (U * D) = unpack U * D := by
  simp only [unpack,lower_mul,upper_mul,submatrix_cols,stack_mul]

theorem repack_frame {U : TwinFrame s} (hu : Frame U) : Frame (repack U) := by
  let f : Fin (s+s) → Fin (s+s) := Sum.elim (fun i => Fin.natAdd s (Fin.rev i))
    (Fin.castAdd s) ∘ finSumFinEquiv.symm
  have he : (repack U).submatrix f id = unpack (repack U) := by
    apply Matrix.ext
    intro i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp only [submatrix_apply,f,Function.comp_apply,Equiv.symm_apply_apply,
      unpack,stack] <;> rfl
  have hv := rank_submatrix_le (repack U) f id
  rw [he,unpack_pack] at hv
  exact Nat.le_antisymm (rank_le_width _) (hu.symm.le.trans hv)

theorem shift_stack (U V : Mat RF s s) :
    shiftBoth s * stack U V = stack (shift s * U) (shift s * V) := by
  apply Matrix.ext
  intro i j
  obtain ⟨b,x,rfl⟩ := slot_surj i
  rw [slot_shift,stack_slot]
  cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,shift_left,stack_slot]

theorem reverse_shift (U : Mat RF s s) :
    shift s * U.submatrix Fin.rev id = ((shift s)ᵀ * U).submatrix Fin.rev id := by
  apply Matrix.ext
  intro i j
  rw [shift_left,submatrix_apply,Matrix.mul_apply]
  split_ifs with h
  · let k : Fin s := ⟨i.val+1,h⟩
    rw [sum_eq_single_of_mem k.rev (mem_univ _)]
    · rw [transpose_apply,shift,of_apply,ite_eq_left (by simp [k];omega),one_mul]
      rfl
    intro v _ hv
    rw [transpose_apply,shift,of_apply,ite_eq_right (by
      intro he;apply hv;apply Fin.ext;simp [k];rw [Fin.val_rev] at he;omega),zero_mul]
  symm
  exact sum_eq_zero fun v _ => by
    rw [transpose_apply,shift,of_apply,ite_eq_right (by rw [Fin.val_rev];omega),zero_mul]

@[expose] def mixedShift (U : TwinFrame s) :=
  stack ((shift s)ᵀ * upper U) (shift s * lower U)

theorem shift_repack (U : TwinFrame s) :
    shiftBoth s * repack U = repack (mixedShift U) := by
  simp only [mixedShift,repack,shift_stack,upper_stack,lower_stack,reverse_shift]

theorem repack_map (U : TwinFrame s) (f : RF → RF) : repack (U.map f) = (repack U).map f := by
  rw [repack,repack,map_stack]
  rfl

theorem mixed_inclusion {U : TwinFrame s} (h : spanCols (mixedShift U) ≤ spanCols (U.map flipRat)) :
    shiftInto (-1) 0 (repack U) := by
  obtain ⟨D,hd⟩ := spanCols_le_iff_mul.mp h
  rw [shiftInto,shift_repack,hd,repack_mul,repack_map,flip_as_twist]
  exact spanCols_mul_le _ _

end CriticalFeedback.Dilation
