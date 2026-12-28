module

public import Solution.ReverseLists

/-!
# Two Vandermonde blocks with one shared column

The coefficient rank example uses powers zero through f and zero through g.
The last column of the first block is the first of the second block.
-/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {n : ℕ}

theorem vandermonde_skip (hq : validQ q) (v : Fin (n+1) → ℝ)
    (h : ∀ r : Fin n, ∑ j, (q^r.val)^j.val * v j = 0)
    (i : Fin (n+1)) (hi : v i = 0) : v = 0 := by
  let u (j : Fin n) := q^(i.succAbove j).val
  have hinj : Function.Injective u := hq.powers.comp (Fin.val_injective.comp i.succAbove_right_injective)
  have hm : IsUnit (vandermonde u) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hinj))
  have hz : (v ∘ i.succAbove) ᵥ* vandermonde u = 0 := by
    funext r
    have hr := h r
    rw [Fin.sum_univ_succAbove _ i,hi,mul_zero,zero_add] at hr
    refine (sum_congr rfl (fun j _ => ?_)).trans hr
    change v (i.succAbove j) * vandermonde u j r = _
    rw [vandermonde_apply,mul_comm]
    simp only [u,← pow_mul,Nat.mul_comm _ r.val]
  have he : v ∘ i.succAbove = 0 := (Matrix.vecMul_injective_iff_isUnit.mpr hm)
    (by dsimp only;rw [hz,zero_vecMul])
  funext j
  exact Fin.succAboveCases i (α := fun x => v x = (0 : Fin (n+1) → ℝ) x) hi
    (fun r => congrFun he r) j

@[expose] def overlap (s : Lists) : Generators s.n :=
  ⟨fun j => if j.val ≤ s.f then X^j.val else 0,
    fun j => if s.f ≤ j.val then X^(j.val-s.f) else 0⟩

theorem overlap_grades (h : s.valid) :
    gradeV s.dF (overlap s).F ∧ gradeV s.dG (overlap s).G := by
  have := h.2.2.1
  have := h.2.2.2
  have hn : s.n = s.f+s.g+1 := rfl
  constructor <;> apply gradeV_nat.mpr <;> intro j <;> simp only [overlap] <;>
    split <;> simp only [natDegree_X_pow,natDegree_zero] <;> omega

@[expose] def sampleBlock (s : Lists) (q : ℝ) (i : Fin s.n) : Mat ℝ s.n s.n :=
  Matrix.of fun r j => if r.val < s.f then
    (if j.val ≤ s.f then (q^r.val)^j.val else 0)
  else if r.val < s.f+s.g then
    (if s.f ≤ j.val then (q^(r.val-s.f))^(j.val-s.f) else 0)
  else if i = j then 1 else 0

@[expose] def leftSlot (s : Lists) (j : Fin (s.f+1)) : Fin s.n :=
  ⟨j.val,by unfold Lists.n;omega⟩

@[expose] def rightSlot (s : Lists) (j : Fin (s.g+1)) : Fin s.n :=
  ⟨s.f+j.val,by unfold Lists.n;omega⟩

theorem left_zero (hq : validQ q) {i : Fin s.n} {v : Fin s.n → ℝ}
    (hz : sampleBlock s q i *ᵥ v = 0) (j : Fin (s.f+1)) (hj : v (leftSlot s j) = 0) :
    v ∘ leftSlot s = 0 := by
  apply vandermonde_skip hq _ _ j hj
  intro r
  let t : Fin s.n := ⟨r.val,by unfold Lists.n;omega⟩
  refine Eq.trans ?_ (congrFun hz t)
  apply Fintype.sum_of_injective (leftSlot s) (fun _ _ e => Fin.ext (congrArg (@Fin.val s.n) e))
  · intro u hu
    have h : ¬ u.val ≤ s.f := fun h => hu ⟨⟨u.val,by omega⟩,rfl⟩
    simp [sampleBlock,t,r.isLt,h]
  · intro u
    simp [sampleBlock,t,r.isLt,leftSlot,show u.val ≤ s.f by omega]

theorem right_zero (hq : validQ q) {i : Fin s.n} {v : Fin s.n → ℝ}
    (hz : sampleBlock s q i *ᵥ v = 0) (j : Fin (s.g+1)) (hj : v (rightSlot s j) = 0) :
    v ∘ rightSlot s = 0 := by
  apply vandermonde_skip hq _ _ j hj
  intro r
  let t : Fin s.n := ⟨s.f+r.val,by unfold Lists.n;omega⟩
  refine Eq.trans ?_ (congrFun hz t)
  have hinj : Function.Injective (rightSlot s) := fun _ _ e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  apply Fintype.sum_of_injective _ hinj
  · intro u hu
    have h : ¬ s.f ≤ u.val := by
      intro h
      have hn : s.n = s.f+s.g+1 := rfl
      exact hu ⟨⟨u.val-s.f,by omega⟩,Fin.ext (Nat.add_sub_of_le h)⟩
    simp [sampleBlock,t,r.isLt,h]
  · intro u
    simp [sampleBlock,t,r.isLt,rightSlot]

theorem overlap_slots (s : Lists) (i : Fin s.n) :
    (∃ j, leftSlot s j = i) ∨ ∃ j, rightSlot s j = i := by
  have hn : s.n = s.f+s.g+1 := rfl
  rcases le_or_gt i.val s.f with hi|hi
  · exact Or.inl ⟨⟨i.val,by omega⟩,rfl⟩
  · exact Or.inr ⟨⟨i.val-s.f,by omega⟩,Fin.ext (Nat.add_sub_of_le hi.le)⟩

theorem block_det_ne (hq : validQ q) (i : Fin s.n) : (sampleBlock s q i).det ≠ 0 := by
  rw [← frame_iff_det,frame_iff_injective]
  change Function.Injective (sampleBlock s q i).toLin'
  rw [injective_iff_map_eq_zero]
  intro v hz
  rw [toLin'_apply] at hz
  have hi := congrFun hz ⟨s.f+s.g,by unfold Lists.n;omega⟩
  simp [sampleBlock,mulVec,dotProduct,ite_mul] at hi
  have he : v (leftSlot s (Fin.last s.f)) = v (rightSlot s 0) := by
    simp [leftSlot,rightSlot]
  have hl : v ∘ leftSlot s = 0 := by
    rcases overlap_slots s i with ⟨j,hj⟩|⟨j,hj⟩
    · exact left_zero hq hz j (by rwa [hj])
    · exact left_zero hq hz _ (he.trans (congrFun (right_zero hq hz j (by rwa [hj])) 0))
  have hr := right_zero hq hz 0 (he.symm.trans (congrFun hl _))
  funext j
  rcases overlap_slots s j with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrFun hl k
  · exact congrFun hr k

end CriticalFeedback.Dilation
