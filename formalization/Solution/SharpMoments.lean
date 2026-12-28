module

public import Solution.ScaleDegree

/-! # Moments at the node scale and full degree of the first limiting factor -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {c D p : RPoly} {b u : ℝ}

theorem Chart.weighted_scale {V : Chart} {t : ℝ} (hp : 0 < t)
    (hn : 0 < V.normN a e (-1)) (M : Moments ℝ a) {k : ℕ} (hk : k ≤ e.g) :
    applyMom a M (X^k*(C (V.core.T e a (-1) t)⁻¹ * dilate t (V.core.H e a (-1)))) =
    t^(e.g-k) * V.ratio a e t * V.weighted a e M t k := by
  rw [mul_left_comm,mom_scale,ratio,weighted]
  simp only [div_eq_mul_inv,mul_inv]
  rw [show t^e.g = t^(e.g-k)*t^k by rw [← pow_add,Nat.sub_add_cancel hk],mul_inv]
  field_simp

theorem ScaleData.moment (s : ScaleData a e ρ v c D p b u) (h : recovered a e y χ ρ v l)
    (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ) {k : ℕ} (hk : k ≤ e.g) :
    applyMom a M (X^k*Hsharp c D) =
      (0:ℝ)^(e.g-k) * u * l.u.coeff (e.s₀+(k+1)) := by
  have hm := moment_limit (tendsto_const_nhds (x := M))
    ((CoeffTendsto.const _ (X^k)).mul s.hLimit.coeffs)
  have ht := ((h.to_zero.pow (e.g-k)).mul s.ratio).mul (h.weighted ha hg hr hk)
  exact tendsto_nhds_unique_of_eventuallyEq hm ht (h.2.1.mono fun i hi =>
    Chart.weighted_scale hi.1 hi.2.2 M hk)

theorem ScaleData.moments (s : ScaleData a e ρ v c D p b u) (h : recovered a e y χ ρ v l)
    (ha : 1 ≤ a) (hg : e.ok a) (hr : Rule a M y χ) :
    (∀ k < e.g, applyMom a M (X^k*Hsharp c D) = 0) ∧
      applyMom a M (X^e.g*Hsharp c D) ≠ 0 := by
  constructor
  · intro k hk
    rw [s.moment h ha hg hr hk.le,zero_pow (by omega : e.g-k ≠ 0),zero_mul,zero_mul]
  rw [s.moment h ha hg hr le_rfl,tsub_self,pow_zero,one_mul,
    show e.s₀+(e.g+1)=e.R by unfold Grades.s₀ Grades.R;omega]
  exact mul_ne_zero s.pos.ne' h.2.2.2.2.2.2.2

theorem ScaleData.degreeC (s : ScaleData a e ρ v c D p b u)
    (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M)
    (hz : ∀ k < e.g, applyMom a M (X^k*Hsharp c D) = 0) :
    c.natDegree = e.g := by
  refine s.cLimit.1.eq_or_lt.resolve_right fun hh => ?_
  have he := mom_zero_product (negArg_degree c).le
    (fun i hi => hz i (hi.trans_lt hh))
  rw [show negArg c * Hsharp c D = c*D * negArg (c*D) by
    rw [negArg_mul];change negArg c * (c*D*negArg D) = _;ring] at he
  exact (hm _ (natDegree_mul_le.trans
    ((Nat.add_le_add s.cLimit.1 s.dLimit.1).trans (hg.mom ha).le))
    (mul_ne_zero (of_norm_one s.normC) (of_norm_one s.normD))).ne' he

end CriticalFeedback.Reflection
