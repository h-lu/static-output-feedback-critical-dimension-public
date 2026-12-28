module

public import Solution.ChebMoments
public import Mathlib.LinearAlgebra.Lagrange

/-! # All roots on the imaginary axis, with their real node parameters -/

public section
noncomputable section
open Real Polynomial Finset
namespace CriticalFeedback

variable {n : ℕ}

theorem roots_saturated {F : Type} [Field F] {f : Polynomial F} (hf : f.natDegree = n)
    (hn : 0 < n) {x : Fin n → F} (hx : Function.Injective x) (he : ∀ i, f.eval (x i) = 0) :
    f.roots.Nodup ∧ ∀ z, f.eval z = 0 ↔ ∃ i, z = x i := by
  classical
  have hne : f ≠ 0 := by rintro rfl;simp at hf;omega
  have hs : univ.image x ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (he i))
  have hl : (univ.image x).card = n := by rw [card_image_of_injective _ hx,card_univ,Fintype.card_fin]
  have ht := Multiset.toFinset_card_le f.roots
  have hu := card_roots' f
  have hi := card_le_card hs
  have h' := Finset.eq_of_subset_of_card_le hs (by omega)
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega),fun z => ?_⟩
  change f.IsRoot z ↔ _
  rw [← mem_roots hne,← Multiset.mem_toFinset,← h']
  simp [eq_comm]

@[expose] def nodeAngle (i : Fin n) := ((i.val:ℝ)+1) * π / ((n:ℝ)+1)
@[expose] def gaussNode (i : Fin n) := 2*cos (nodeAngle i)

theorem nodeAngle_bounds (i : Fin n) : 0 < nodeAngle i ∧ nodeAngle i < π := by
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  refine ⟨by unfold nodeAngle;positivity,(div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right (by linarith) pi_pos

theorem gaussNode_strict : StrictAnti (gaussNode (n := n)) := by
  intro i j hij
  have h (k : Fin n) : nodeAngle k ∈ Set.Icc (0:ℝ) π :=
    ⟨(nodeAngle_bounds k).1.le,(nodeAngle_bounds k).2.le⟩
  refine mul_lt_mul_of_pos_left (strictAntiOn_cos (h i) (h j) ?_) (by norm_num : (0:ℝ) < 2)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (add_lt_add_left
    (show (i.val:ℝ) < j.val by exact_mod_cast hij) _) pi_pos) (by positivity)

theorem gaussNode_inside (i : Fin n) : inside (gaussNode i) := by
  obtain ⟨hp,hq⟩ := nodeAngle_bounds i
  have h : nodeAngle i ∈ Set.Icc (0:ℝ) π := ⟨hp.le,hq.le⟩
  have hu := strictAntiOn_cos h (Set.right_mem_Icc.mpr pi_pos.le) hq
  have hv := strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le) h hp
  rw [cos_pi] at hu
  rw [cos_zero] at hv
  unfold inside gaussNode
  constructor <;> linarith

theorem gaussNode_zero (i : Fin n) : (S n).eval (gaussNode i) = 0 := by
  have he : ((n:ℝ)+1) * nodeAngle i = (((i.val+1:ℕ):ℝ)) * π := by
    rw [nodeAngle,mul_div_cancel₀ _ (by positivity),Nat.cast_succ]
  have hp := S_sine n (nodeAngle i)
  rw [he,sin_nat_mul_pi] at hp
  exact (mul_eq_zero.mp hp).resolve_right
    (sin_pos_of_pos_of_lt_pi (nodeAngle_bounds i).1 (nodeAngle_bounds i).2).ne'

namespace Dilation

theorem axis_I_injective : Function.Injective (fun y : ℝ => Complex.I * y) :=
  fun _ _ e => Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero e)

theorem P_node (i : Fin n) : axis (P n) (gaussNode i) = 0 := by
  rw [P_axis,gaussNode_zero,Complex.ofReal_zero,mul_zero]

theorem P_nodes (hn : 0 < n) : ((P n).map Complex.ofRealHom).roots.Nodup ∧
    ∀ z, (P n).eval₂ Complex.ofRealHom z = 0 ↔ ∃ i : Fin n, z = Complex.I * gaussNode i := by
  simp only [← eval_map]
  apply roots_saturated _ hn (axis_I_injective.comp gaussNode_strict.injective)
  · exact fun i => by rw [eval_map];exact P_node i
  rw [natDegree_map,P_degree]

end Dilation
end CriticalFeedback
