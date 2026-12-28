module

public import Solution.LineDerivatives

/-! # Lagrange interpolation and the last coefficient -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback

theorem Converges.at_point {n : ℕ} {f : ℕ → RPoly} {p : RPoly} (hf : Converges atTop n f p)
    (z : ℝ) : Tendsto (fun i => (f i).eval z) atTop (𝓝 (p.eval z)) := by
  exact hf.linear { toFun := Polynomial.eval z
                    map_add' := fun f g => eval_add
                    map_smul' := fun c f => by rw [smul_eq_C_mul,eval_mul,eval_C];rfl }

namespace Dilation
variable {l : ℕ} {E Q p : RPoly} {w : Fin l → ℝ}

theorem nodal_eq (hm : E.Monic) (hd : E.natDegree = l)
    (hw : Function.Injective w) (hz : ∀ i, E.eval (w i) = 0) :
    E = Lagrange.nodal univ w := by
  apply eq_of_degree_le_of_eval_index_eq univ hw.injOn
  · rw [degree_eq_natDegree hm.ne_zero,hd,card_univ,Fintype.card_fin]
  · rw [degree_eq_natDegree hm.ne_zero,hd,Lagrange.degree_nodal,card_univ,Fintype.card_fin]
  · rw [hm.leadingCoeff,Lagrange.nodal_monic.leadingCoeff]
  exact fun i hi => (hz i).trans (Lagrange.eval_nodal_at_node hi).symm

theorem nodal_deriv (hm : E.Monic) (hd : E.natDegree = l)
    (hw : Function.Injective w) (hz : ∀ i, E.eval (w i) = 0) (i : Fin l) :
    (derivative E).eval (w i) = ∏ j ∈ univ.erase i, (w i-w j) := by
  rw [nodal_eq hm hd hw hz,Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)]
  simp [Lagrange.nodal,eval_prod]

theorem nodal_deriv_ne (hm : E.Monic) (hd : E.natDegree = l)
    (hw : Function.Injective w) (hz : ∀ i, E.eval (w i) = 0) (i : Fin l) :
    (derivative E).eval (w i) ≠ 0 := by
  rw [nodal_deriv hm hd hw hz]
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hw h).symm

theorem nodal_sum (hm : E.Monic) (hd : E.natDegree = l)
    (hw : Function.Injective w) (hz : ∀ i, E.eval (w i) = 0) (hp : p.natDegree < l) :
    ∑ i, p.eval (w i) / (derivative E).eval (w i) = p.coeff (l-1) := by
  have hd' : p.degree < ((univ : Finset (Fin l)).card : WithBot ℕ) := by
    rw [card_univ,Fintype.card_fin]
    exact (degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hp)
  have he := Lagrange.coeff_eq_sum hw.injOn hd'
  rw [card_univ,Fintype.card_fin] at he
  simp_rw [nodal_deriv hm hd hw hz]
  exact he.symm

theorem nodal_product_sum (hm : E.Monic) (hd : E.natDegree = l)
    (hw : Function.Injective w) (hz : ∀ i, E.eval (w i) = 0)
    (hq : ∀ i, Q.eval (w i) ≠ 0) (hp : p.natDegree < l) :
    ∑ i, (Q*p).eval (w i) / ((derivative E).eval (w i)*Q.eval (w i)) = p.coeff (l-1) := by
  rw [← nodal_sum hm hd hw hz hp]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,mul_comm (Q.eval _),mul_div_mul_right _ _ (hq i)]

@[expose] def nodalMean (E Q : RPoly) (w : Fin l → ℝ) (p : RPoly) :=
  ∑ i, p.eval (w i) / ((derivative E).eval (w i)*Q.eval (w i))

theorem nodalMean_scale (E Q : RPoly) (w : Fin l → ℝ) (p : RPoly) (c : ℝ) :
    nodalMean E Q w (C c*p) = c * nodalMean E Q w p := by
  simp only [nodalMean,eval_mul,eval_C,mul_div_assoc,mul_sum]

theorem nodalMean_limit {a : ℕ} {u : ℕ → RPoly} (E Q : RPoly) (w : Fin l → ℝ)
    (hu : PolyLimit a u p) : Tendsto (fun i => nodalMean E Q w (u i)) atTop (𝓝 (nodalMean E Q w p)) :=
  tendsto_finsetSum _ fun i _ => (hu.at_point (w i)).div_const _

end Dilation
end CriticalFeedback
