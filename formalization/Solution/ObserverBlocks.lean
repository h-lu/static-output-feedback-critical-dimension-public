module

public import Solution.ComplexSections

/-!
# Observable plants in companion coordinates (Lemma 2.2)

A change of rows converts the observability stack to one satisfying the
companion recursion. Its kernel is invariant under the state matrix and is
annihilated by the output, so observability makes the change invertible.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Bridge
open Companion
variable {m p n : ℕ}

@[expose] def blocks (p : ℕ) (F : ℕ → Mat ℝ m n) : Mat ℝ (m*p) n :=
  Matrix.of fun i j => F (pos m p i).1.val (pos m p i).2 j

theorem blocks_mul (F : ℕ → Mat ℝ m n) (A : Mat ℝ n m) :
    blocks p F * A = blocks p fun i => F i * A := by
  ext i j
  rfl

theorem readout_blocks (hp : 0 < p) (F : ℕ → Mat ℝ m n) :
    readout ℝ m p * blocks p F = F 0 := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (pos m p).symm, Fintype.sum_prod_type]
  let : NeZero p := ⟨hp.ne'⟩
  simp [readout, blocks, ite_mul, Fin.val_eq_zero_iff, ite_and]

theorem shift_blocks (F : ℕ → Mat ℝ m n) (h : F p = 0) :
    shift ℝ m p * blocks p F = blocks p fun i => F (i+1) := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (pos m p).symm, Fintype.sum_prod_type]
  let k := (pos m p i).1.val + 1
  have hk : k ≤ p := (pos m p i).1.isLt
  change _ = F k (pos m p i).2 j
  simp only [shift, blocks, of_apply, Equiv.apply_symm_apply, ite_mul, one_mul, zero_mul]
  rcases hk.eq_or_lt with he | he
  · rw [show F k = 0 by rw [he,h]]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    exact ite_eq_right fun hh => a.isLt.ne (hh.1.symm.trans he)
  · have ht (a : Fin p) : (pos m p i).1.val + 1 = a.val ↔ (⟨k,he⟩ : Fin p) = a :=
      by rw [Fin.ext_iff]
    simp [ht,ite_and]

theorem observability_eq (S : Plant m p) :
    observability S = blocks p (fun i => S.2.2 * S.1 ^ i) := rfl

/-- Block column extraction with a reversed block number. -/
@[expose] def reverseCol (Q : Mat ℝ m (m*p)) (i : ℕ) : Mat ℝ m m :=
  Matrix.of fun a b =>
    if h : p-1-i < p then Q a ((pos m p).symm (⟨p-1-i,h⟩,b)) else 0

theorem times_stack (Q : Mat ℝ m (m*p)) (F : ℕ → Mat ℝ m n) :
    Q * blocks p F = ∑ i ∈ Finset.range p, reverseCol Q i * F (p-1-i) := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (pos m p).symm, Fintype.sum_prod_type,
    Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : p-1-k.val = (Fin.revPerm k).val := by
    change p-1-k.val = k.rev.val
    rw [Fin.val_rev]
    omega
  simp only [Matrix.mul_apply,reverseCol,blocks,of_apply,Equiv.apply_symm_apply,
    he,dite_eq_left (Fin.revPerm k).isLt]

theorem companion_rows (S : Plant m p) (ho : (observability S).det ≠ 0) :
    ∃ (F : ℕ → Mat ℝ m (m*p)) (D : ℕ → Mat ℝ m m),
      F 0 = S.2.2 ∧ F p = 0 ∧ ∀ i, F (i+1) = F i * S.1 + D i * S.2.2 := by
  let G := fun i : ℕ => S.2.2 * S.1 ^ i
  let Q := G p * (observability S)⁻¹
  let D := fun i => -reverseCol Q i
  let F := fun k => G k + ∑ i ∈ Finset.range k, D i * G (k-1-i)
  have step (k : ℕ) : G (k+1) = G k * S.1 := by simp [G, pow_succ, Matrix.mul_assoc]
  have start : G 0 = S.2.2 := by simp [G]
  refine ⟨F,D,by simp [F,start],?_,?_⟩
  · have hQ : Q * blocks p G = G p := by
      change (G p * (observability S)⁻¹) * observability S = _
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ho), Matrix.mul_one]
    rw [times_stack] at hQ
    simp only [F,D,Matrix.neg_mul, Finset.sum_neg_distrib,hQ, add_neg_cancel]
  · intro k
    simp only [F,step,Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,start,
      Matrix.add_mul,Matrix.sum_mul,add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < k := Finset.mem_range.mp hi
    rw [show k-i = k-1-i+1 by omega,step,Matrix.mul_assoc (D i)]

theorem conjugating_blocks (hp : 0 < p) (S : Plant m p)
    (ho : (observability S).det ≠ 0) :
    ∃ (T : Mat ℝ (m*p) (m*p)) (L : Mat ℝ (m*p) m),
      T.det ≠ 0 ∧ T * S.1 * T⁻¹ = shift ℝ m p - L * readout ℝ m p ∧
        S.2.2 * T⁻¹ = readout ℝ m p := by
  obtain ⟨F,D,h0,hp',hs⟩ := companion_rows S ho
  let T := blocks p F
  let L := blocks p D
  have hC : readout ℝ m p * T = S.2.2 := (readout_blocks hp F).trans h0
  have hA : T * S.1 = shift ℝ m p * T - L * S.2.2 := by
    dsimp only [T,L]
    rw [shift_blocks F hp']
    ext i j
    simp only [Matrix.sub_apply,Matrix.mul_apply,blocks,of_apply,hs,Matrix.add_apply,
      add_sub_cancel_right]
  have ht : T.det ≠ 0 := by
    apply frame_iff_det.mp
    apply frame_iff_injective.mpr
    change Function.Injective T.toLin'
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    change T *ᵥ v = 0 at hv
    have hk : ∀ k : ℕ, T *ᵥ (S.1 ^ k *ᵥ v) = 0 := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, mulVec_mulVec _ T, hA, Matrix.sub_mulVec,
          ← mulVec_mulVec, ← mulVec_mulVec, ← hC, ← mulVec_mulVec, ih]
        simp
    apply Matrix.mulVec_injective_of_det_ne_zero ho
    rw [mulVec_zero]
    funext i
    have h : (S.2.2 * S.1 ^ (pos m p i).1.val) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, ← hC, ← mulVec_mulVec, hk, mulVec_zero]
    exact congrFun h (pos m p i).2
  have hi := mul_nonsing_inv T (isUnit_iff_ne_zero.mpr ht)
  have hc : S.2.2 * T⁻¹ = readout ℝ m p := by rw [← hC, Matrix.mul_assoc, hi, Matrix.mul_one]
  refine ⟨T,L,ht,?_,hc⟩
  rw [hA, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc L, hi, Matrix.mul_one,hc]

end CriticalFeedback.Bridge
