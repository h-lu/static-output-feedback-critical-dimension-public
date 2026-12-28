module

public import Solution.GaussNodes

/-! # Positive quadrature from squares of real cardinal polynomials -/

public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback

variable {n : ℕ}

theorem moment_vanish (hn : 0 < n) {f : RPoly} (hf : f.natDegree ≤ 2*n-1)
    (he : ∀ i : Fin n, f.eval (gaussNode i) = 0) : moment f = 0 := by
  obtain ⟨hm,hd⟩ := S_shape n
  have hu : S n ≠ 1 := by intro e;rw [e,natDegree_one] at hd;omega
  have hr : f %ₘ S n = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ gaussNode_strict.injective
    · intro i
      rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,gaussNode_zero,he,zero_mul,sub_zero]
    rw [Fintype.card_fin]
    exact (natDegree_modByMonic_lt f hm hu).trans_eq hd
  have hs : (f /ₘ S n).natDegree < n := by rw [natDegree_divByMonic _ hm,hd];omega
  have h := modByMonic_add_div f (S n)
  rw [hr,zero_add] at h
  exact (congrArg moment h).symm.trans ((moment_top hs.le).trans (coeff_eq_zero_of_natDegree_lt hs))

@[expose] def cardinalSquare (i : Fin n) :=
  (Lagrange.basis univ (gaussNode (n := n)) i)^2

theorem cardinal_degree (i : Fin n) : (cardinalSquare i).natDegree ≤ 2*n-1 := by
  rw [cardinalSquare,natDegree_pow,Lagrange.natDegree_basis gaussNode_strict.injective.injOn
    (mem_univ i),card_univ,Fintype.card_fin]
  omega

theorem cardinal_positive (i : Fin n) : 0 < moment (cardinalSquare i) :=
  moment_square (Lagrange.basis_ne_zero gaussNode_strict.injective.injOn (mem_univ i))

theorem cardinal_interpolate (p : RPoly) (i : Fin n) :
    (∑ j : Fin n, p.eval (gaussNode j) • cardinalSquare j).eval (gaussNode i) =
      p.eval (gaussNode i) := by
  rw [eval_finsetSum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [smul_eq_C_mul,eval_mul,eval_C,cardinalSquare,eval_pow,
      Lagrange.eval_basis_self gaussNode_strict.injective.injOn (mem_univ i),one_pow,mul_one]
  intro j _ hj
  rw [smul_eq_C_mul,eval_mul,cardinalSquare,eval_pow,Lagrange.eval_basis_of_ne hj (mem_univ i)]
  simp

theorem gauss_moment (hn : 0 < n) {f : RPoly} (hf : f.natDegree ≤ 2*n-1) :
    moment f = ∑ i : Fin n, moment (cardinalSquare i) * f.eval (gaussNode i) := by
  let p := ∑ i : Fin n, f.eval (gaussNode i) • cardinalSquare i
  have hp : p.natDegree ≤ 2*n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans (cardinal_degree i)
  have ht : momentMap (f-p) = 0 := moment_vanish hn
    (natDegree_sub_le _ _ |>.trans (max_le hf hp)) fun i => by
      rw [eval_sub,show p = _ from rfl,cardinal_interpolate,sub_self]
  unfold p at ht
  rw [map_sub,sub_eq_zero,map_sum] at ht
  exact ht.trans (sum_congr rfl fun i _ => (map_smul momentMap _ _).trans (mul_comm _ _))

namespace Dilation

theorem axis_real_polynomial (p : RPoly) : ∃ f : RPoly, f.natDegree ≤ p.natDegree ∧
    ∀ y, f.eval y = (axis p y).re := by
  let c (i : ℕ) := ((p.coeff i : ℂ) * Complex.I^i).re
  refine ⟨∑ i ∈ range (p.natDegree+1), C (c i) * X^i,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  intro y
  change _ = (axisHom y p).re
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _),map_sum,Complex.re_sum]
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  change _ = (eval₂ Complex.ofRealHom (Complex.I*y) (C _ * X^i)).re
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,mul_pow,← mul_assoc,Complex.ofRealHom_eq_coe,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem gaussianRule : GaussianRule := by
  intro L hL
  refine ⟨gaussNode,fun i => moment (cardinalSquare i),gaussNode_strict.injective,
    fun i => ⟨gaussNode_inside i,cardinal_positive i,P_node i⟩,(P_nodes hL).2,?_⟩
  intro F hF
  obtain ⟨f,hf,he⟩ := axis_real_polynomial F
  have ht := gauss_moment hL (hf.trans hF)
  simpa only [moment,he,sc] using ht

end Dilation
end CriticalFeedback
