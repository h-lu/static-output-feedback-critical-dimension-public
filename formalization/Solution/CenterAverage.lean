module

public import Solution.CenterCosts

/-! # Vanishing of the first limiting average at the reversed nodes -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {q a : ℝ} {U G : Vec (layout d).n}
  {w : Fin (ell d) → ℝ} {π j : ℕ}

theorem center_nonzero (hd : d.valid) {z : ℝ} (hz : (E₀ d).eval z = 0) :
    (V₀ d).eval z ≠ 0 := by
  have := hd.2.2.1
  have := hd.L_four
  have hh : IsCoprime (V₀ d) (E₀ d) := by
    rw [V₀_eq,E₀_eq]
    rcases show d.e = 0 ∨ d.e = 1 by omega with he|he
    · rw [show d.L-d.e = top d+1 by unfold top;omega]
      exact reverseP_coprime _
    rw [show top d = d.L-d.e+1 by unfold top;omega]
    exact (reverseP_coprime _).symm
  intro h
  obtain ⟨A,B,he⟩ := hh
  have ht := congrArg (Polynomial.eval z) he
  simp [h,hz] at ht

theorem ell_two (hd : d.valid) (hc : d.centered) : 2 ≤ ell d := by
  have := (parity_ell hd hc).1
  have := hd.L_four
  have := hd.2.2.1
  omega

theorem average_zero (hd : d.valid) (hc : d.centered)
    (hw : Function.Injective w) (hz : ∀ i, (E₀ d).eval (w i) = 0)
    {D H : RPoly} (hD : grade (↑(d.L-2-d.e:ℕ)) D) :
    nodalMean (E₀ d) (V₀ d) w (oddPart (sqSub (V₀ d)*D+X^d.e*sqSub (E₀ d)*H)) = 0 := by
  have ha : (oddPart D).natDegree < ell d-1 := by
    apply (oddPart_degree _).trans_lt
    have := grade_nat.mp hD
    have := (parity_ell hd hc).1
    have := ell_two hd hc
    omega
  obtain ⟨hm,he,_⟩ := center_degree hd hc
  have ht := nodal_product_sum hm he hw hz (fun i => center_nonzero hd (hz i))
    (ha.trans_le (Nat.sub_le _ _))
  rw [coeff_eq_zero_of_natDegree_lt ha] at ht
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i _ => ?_
  have hv : (oddPart (X^d.e*sqSub (E₀ d)*H)).eval (w i) = 0 := by
    rw [mul_comm _ (sqSub _),mul_assoc,oddPart_mul]
    simp [hz]
  rw [oddPart_add,eval_add,hv,add_zero]
  simp [oddPart_mul]

theorem First.mean (h : First d q U G a) (hd : d.valid) (hc : d.centered) (hq : validQ q)
    (hπ : π ≤ 1) (hj : ((layout d).g-1)/2 ≤ j)
    (hw : Function.Injective w) (hz : ∀ i, (E₀ d).eval (w i) = 0) :
    let s := layout d
    let T := deriv (part π (reflect s.dG ∘ G)) j
    nodalMean (E₀ d) (V₀ d) w
      (test (mpart 1 (divided q⁻¹ (reflect s.h ∘ U))) T (deriv T 1)) = 0 := by
  obtain ⟨x,hx,hu,hg,_⟩ := h.reverse hd hc hq
  obtain ⟨_,_,hne,hdeg,hnw⟩ := center_degree hd hc
  have hh : d.L-2-d.e < (X^d.e*sqSub (E₀ d)).natDegree := by rw [hdeg];have := hd.L_four;omega
  have hT := (hg.part π).deriv j
  have hv := (hu.divided (q := q⁻¹)).test hT.square (hT.deriv 1).square
  obtain ⟨D,H,hD,_,he⟩ := relation_limit hx.2.1 hx.2.2 hne hnw (reversed_coprime hd) (Or.inl hh)
    hv.coeffs (fun i => high_relation hd hc hq.inv (hx.1 i) hπ hj)
  dsimp only
  rw [← test_odd,he]
  exact average_zero hd hc hw hz hD

end CriticalFeedback.Dilation.Centered
