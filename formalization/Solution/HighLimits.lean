module

public import Solution.FirstExtraction

/-! # The two leading identities at the first limit -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback

theorem Converges.neg {n : ℕ} {f : ℕ → RPoly} {F : RPoly} (hf : Converges atTop n f F) :
    PolyLimit n (fun i => -f i) (-F) := by
  refine ⟨by simpa using hf.1,hf.2.1.mono (fun i hi => by simpa using hi),?_⟩
  intro j
  simp only [coeff_neg]
  exact (hf.coeffs j).neg

namespace Dilation.Centered
variable {d : Size} {q a : ℝ} {x : ℕ → Sample (layout d)}
  {U G : Vec (layout d).n} {B V : RPoly}

@[expose] def highValue (d : Size) (U G : Vec (layout d).n) :=
  X^(d.b-1) * applyV U (constV (vCoeff G (layout d).dG))

theorem high_coeffs {u g : ℕ → Vec (layout d).n}
    (hu : vlim (layout d).h u U) (hg : vlim (layout d).dG g G) :
    CoeffTendsto atTop (fun i => highValue d (u i) (g i)) (highValue d U G) :=
  (CoeffTendsto.const _ _).mul (hu.apply (hg.coeff _)).coeffs

theorem normal.high_lim (hx : normal d q x) (hd : d.valid) (hq : validQ q)
    (hu : vlim (layout d).h (fun i => covector (layout d) q (x i)) U)
    (hg : vlim (layout d).dG (fun i => (x i).rows.G) G) :
    PolyLimit (d.L-1) (fun i => highRow d q (x i)) (highValue d U G) := by
  apply (high_coeffs hu hg).in_grade
  refine Eventually.of_forall fun i => ?_
  obtain ⟨_,_,_,_,_,h,_⟩ := factor_with_high hd hq (hx.1.1 i)
  exact grade_nat.mp h

theorem normal.high_limits (hx : normal d q x) (hd : d.valid) (hc : d.centered) (hq : validQ q)
    (hv : PolyLimit (d.L-1) (fun i => highRow d q (x i)) V)
    (ha : Tendsto (fun i => μ (layout d) q (x i)) atTop (𝓝 a))
    (hb : PolyLimit (top d) (monoSeq d q x) B) :
    let s := layout d
    ∃ D H : RPoly, D.natDegree ≤ d.L-1 ∧ H.natDegree ≤ top d-1 ∧
      -(B * V) = P (top d)*D + P (d.L-d.e)*H ∧
      (d.e = 0 → D.coeff (top d) = -(V.coeff (d.L-1) / q^s.g) ∧
        a = q^(s.g*d.b)*V.coeff (d.L-1)) ∧
      (d.e = 1 → H.coeff (d.L-1) =
        -(a * q^(s.g.choose 2) / q^(TG s) * (q^s.g-1))) := by
  choose D H hdD hdH he h₀ h₁ using highComparison d hd hc q x hq hx
  have ht : top d-1 < (P (top d)).natDegree := by rw [P_degree,top];have := hd.L_four;omega
  obtain ⟨φ,A,C,hφ,hD,hH,heq⟩ := separate_limits hx.1.2.1 hx.1.2.2
    (P_shape _).1.ne_zero (P_shape _).1.ne_zero (center_coprime hd) (Or.inr ht)
    hdD hdH (hb.prod hv).neg he
  have hu := ha.comp hφ.tendsto_atTop
  have hw := (hv.coeffs (d.L-1)).comp hφ.tendsto_atTop
  refine ⟨A,C,hD.1,hH.1,heq,fun hz => ⟨?_,?_⟩,fun hz => ?_⟩
  · exact tendsto_nhds_unique (hD.coeffs _) ((hw.div_const _).neg.congr'
      (Eventually.of_forall fun i => (h₀ (φ i) hz).1.symm))
  · exact tendsto_nhds_unique hu ((hw.const_mul _).congr'
      (Eventually.of_forall fun i => (h₀ (φ i) hz).2.symm))
  exact tendsto_nhds_unique (hH.coeffs _) ((((hu.mul_const _).div_const _).mul_const _).neg.congr'
    (Eventually.of_forall fun i => (h₁ (φ i) hz).symm))

end Dilation.Centered
end CriticalFeedback
