module

public import Solution.ValueBlocks

/-! # The normalized dual prefix is a constant times a fixed-grade reversal -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {m p D E k l r : ℕ} {q : ℝ}

theorem ratio_reflect {P Q : RPoly} {a b : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hp : P.natDegree ≤ r)
    (h : ∀ z : ℝ, z ≠ 0 → z^a*P.eval z = c*z^(a+b+r)*((z⁻¹)^b * Q.eval z⁻¹)) :
    Q = C c⁻¹ * reflect r P := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro z hz
  have hz' : z ≠ 0 := ne_of_gt hz
  let := invertibleOfNonzero hz'
  have hr := eval₂_reflect_mul_pow (RingHom.id ℝ) z r (reflect r P)
    (natDegree_reflect_le.trans (max_le le_rfl hp))
  rw [eval₂_id,eval₂_id,reflect_reflect,invOf_eq_inv] at hr
  change Q.eval z = (C c⁻¹ * reflect r P).eval z
  have he := h z⁻¹ (inv_ne_zero hz')
  rw [inv_inv,pow_add,pow_add,inv_pow,inv_pow,inv_pow] at he
  rw [eval_mul,eval_C,← hr]
  field_simp at he ⊢
  linear_combination -he

theorem shifted_prefix (hm : k+l=m) (q : ℝ) (H : Generators m) :
    shiftedDet k q 0 H = X^(ν k l) * prefixPoly k l q 0 H := by
  rw [shifted_eq q 0 H hm,prefix_eq q 0 H hm,map_zero,sub_zero]

theorem complement_prefix (hm : k+l=m) (hp : E+1-l+(D+1-k)=p)
    (hk : k ≤ D+1) (hl : l ≤ E+1) (hq : validQ q)
    {H : Generators m} (hh : paired D E H)
    {Z : Mat ℝ (D+1+(E+1)) p} (hz : Frame Z)
    (ha : (stack (coefficients D H.F) (coefficients E H.G))ᵀ * Z = 0)
    (hr : k*(D+1-k)+l*(E+1-l) = r) (hd : (prefixPoly k l q 0 H).natDegree ≤ r) :
    ∃ c : ℝ, c ≠ 0 ∧ prefixPoly (E+1-l) (D+1-k) q 0 (weightedRows D E q Z) =
      C c * reflect r (prefixPoly k l q 0 H) := by
  have hn : m+p = D+1+(E+1) := by omega
  obtain ⟨c,hc,he⟩ := complement_det hn hh.2.2 hz ha (primal_frame hm hk hl hq)
    (dual_frame_pair hp hq) (primal_orthogonal hm hp hq)
  have ha' : (D+1).choose 2+(E+1).choose 2 = ν k l + ν (E+1-l) (D+1-k) + r := by
    rw [choose_complement hk,choose_complement hl,ν,ν,← hr]
    omega
  refine ⟨c⁻¹,inv_ne_zero hc,ratio_reflect (a := ν k l) (b := ν (E+1-l) (D+1-k)) hc hd ?_⟩
  intro z h
  have ht := he _ _ (change_inverse D E h) (diagonal_transpose _)
  rw [primal_det hm H hh.1 hh.2.1,dual_det,change_det,ha',shifted_prefix hm,
    shifted_prefix hp,eval_mul,eval_X_pow,eval_mul,eval_X_pow] at ht
  exact ht

end CriticalFeedback.Dilation.Move
