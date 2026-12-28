module

public import Solution.HighLimits

/-! # Semicircle averages of the first limiting polynomials -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Centered
variable {d : Size} {q a : ℝ} {x : ℕ → Sample (layout d)}
  {U G : Vec (layout d).n} {B V : RPoly}

@[expose] def factorW (d : Size) (q : ℝ) :=
  let s := layout d
  sign (d.L-1)*q^(s.g.choose 2)/q^(TG s)*(q^s.g-1)

@[expose] def comparison (d : Size) (q a : ℝ) (B V : RPoly) : Prop :=
  let s := layout d
  grade (top d) B ∧ B.coeff (top d) = 1 ∧
  energy q B = sign (top d)*(q⁻¹)^(top d) ∧ V.natDegree ≤ d.L-1 ∧
  (d.e = 0 → sc (B*V) = sign (top d)*(V.coeff (d.L-1)/q^s.g) ∧
    a = q^(s.g*d.b)*V.coeff (d.L-1)) ∧
  (d.e = 1 → sc (B*V) = a*factorW d q)

theorem normal.compare (hx : normal d q x) (hd : d.valid) (hc : d.centered) (hq : validQ q)
    (hv : PolyLimit (d.L-1) (fun i => highRow d q (x i)) V)
    (ha : Tendsto (fun i => μ (layout d) q (x i)) atTop (𝓝 a))
    (hb : PolyLimit (top d) (monoSeq d q x) B) : comparison d q a B V := by
  obtain ⟨D,H,hD,hH,he,h₀,h₁⟩ := hx.high_limits hd hc hq hv ha hb
  refine ⟨grade_nat.mpr hb.1,hx.first_top hd hq hb,hx.first_energy hd hq hb,hv.1,?_,?_⟩
  have ht := congrArg sc he
  rw [sc_neg,sc_add] at ht
  · intro hz
    have hj : top d = d.L-1 := by simp [top,hz]
    have := hd.L_four
    have hw : H.natDegree < d.L-d.e := by omega
    rw [sc_top (hD.trans hj.ge),sc_top hw.le,coeff_eq_zero_of_natDegree_lt hw,
      (h₀ hz).1,mul_zero,add_zero,mul_neg,neg_inj] at ht
    exact ⟨ht,(h₀ hz).2⟩
  intro ho
  have hj : D.natDegree < top d := by unfold top;omega
  have hw : H.natDegree ≤ d.L-d.e := by unfold top at hH;omega
  have ht := congrArg sc he
  rw [sc_neg,sc_add,sc_top hj.le,coeff_eq_zero_of_natDegree_lt hj,sc_top hw,ho,h₁ ho,
    mul_zero,zero_add,mul_neg,neg_inj] at ht
  rw [ht,factorW]
  ring

theorem First.compare (h : First d q U G a) (hd : d.valid) (hc : d.centered) (hq : validQ q)
    (hp : ∀ D, grade (top d) D → D ≠ 0 → 0 < energy q D) :
    ∃ B, comparison d q a B (highValue d U G) := by
  obtain ⟨x,hx,hu,hg,ha⟩ := h
  obtain ⟨φ,B,hφ,hb,_⟩ := hx.first_exists hd hq hp
  exact ⟨B,(hx.along hφ.tendsto_atTop).compare hd hc hq
    ((hx.high_lim hd hq hu hg).along hφ.tendsto_atTop) (ha.comp hφ.tendsto_atTop) hb⟩

end CriticalFeedback.Dilation.Centered
