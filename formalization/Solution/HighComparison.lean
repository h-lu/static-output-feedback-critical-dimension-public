module

public import Solution.SecondRatio

/-! # Both leading coefficient comparisons for a normalized sample -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation.Centered

theorem highComparison : HighComparison := by
  intro d hd _ q x hq hn
  dsimp only
  intro i
  let s := layout d
  let y := x i
  have hx : sampleAt s q y := hn.1.1 i
  have hs : s.valid := valid hd
  have hb := hd.2.1
  have hw : s.wGrade = d.L := w_grade hd
  have ht : s.jGrade = top d := j_grade hd
  have hg : s.dG = s.g+d.b := dG_eq hd
  have hj : y.J.coeff s.jGrade = 1 := ht.symm ▸ (hn.2 i).2.2.1
  have hL := hd.a_lt_L
  have ha := hd.1
  have := top_add hd
  obtain ⟨D,hD,hdD,hcD⟩ := high_multiplier (d := d.L-1) (b := d.b) (f := s.f)
    (r := s.wGrade+s.g+s.pow) (q := q) (z := sign s.g*y.σ*y.α/q^s.pow)
    hs.nF hx.1.1 hx.1.2.1 (by omega)
    (by rw [Nat.sub_add_cancel hs.1];exact hs.spanG)
    (by have := hs.powF;omega)
  obtain ⟨H,hH,hdH,hcH⟩ := high_multiplier (d := top d-1) (b := d.b) (f := s.f)
    (r := s.jGrade+s.f+s.pow) (q := q) (z := y.σ*y.β/q^s.pow)
    hs.nG hx.1.1 hx.1.2.1 (by omega)
    (by rw [Nat.sub_add_cancel hs.2.1];exact hs.spanF)
    (by have := hs.powG;omega)
  rw [← hs.MJ] at hD
  rw [← hs.MW] at hH
  refine ⟨C (ρ s q y)⁻¹*D,C (ρ s q y)⁻¹*H,hdD.scale _,hdH.scale _,
    high_identity hs hq hx hb hD hH,?_,?_⟩
  · intro he
    constructor
    · rw [top,he,add_zero,coeff_C_mul,hcD]
      exact first_ratio hd hq hx
    have hnW : y.W.coeff d.L = 1 := by simpa only [he,Nat.sub_zero] using (hn.2 i).2.2.2
    have hμ := mu_high hd hq hx
    rw [hnW,mul_one] at hμ
    exact hμ
  intro he
  rw [show d.L-1 = top d-1 by omega,coeff_C_mul,hcH]
  exact second_ratio hs hq hx hj

end CriticalFeedback.Dilation.Centered
