module

public import Solution.PrecedingShift

/-! # The exact top coefficient at the preceding shift -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation.Centered
variable {s : Lists} {q : ℝ} {x : Sample s} {d : Size}

theorem common_top (hx : sampleAt s q x) (hj : x.J.coeff s.jGrade = 1) :
    x.σ * (common s q x.rows (step q x.rows.F s.f)).coeff (s.jGrade+s.f+s.pow) = x.α := by
  have he := hx.apply (step q x.rows.F s.f)
  rw [hx.J,mul_assoc (C x.α)] at he
  have ht := congrArg (fun p : RPoly => p.coeff (s.jGrade+s.f+s.pow)) he
  rw [coeff_X_pow_mul,coeff_C_mul,coeff_X_pow_mul,hj,mul_one,coeff_C_mul] at ht
  exact ht.symm

theorem rho_ne (hq : validQ q) (hx : sampleAt s q x) : ρ s q x ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq.ne))
    hx.2.2.1) (pow_ne_zero _ hq.ne)

theorem backward_top (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    (hj : x.J.coeff s.jGrade = 1) :
    (backward s q x).coeff s.jGrade = ρ s q x := by
  have he := hx.shift x.rows.F
  rw [← (backward_grade hs hq hx).1,mul_assoc (C _)] at he
  have ht := congrArg (fun p : RPoly => p.coeff (s.jGrade+s.f+s.pow)) he
  rw [coeff_C_mul,coeff_X_pow_mul,coeff_X_pow_mul,coeff_C_mul,raw_leading hs hx] at ht
  rw [ρ,eq_div_iff (pow_ne_zero s.pow hq.ne),mul_comm,ht,← common_top hx hj]
  ring

theorem monicBack_grade (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    grade s.jGrade (monicBack s q x) := (backward_grade hs hq hx).2.scale _

theorem monicBack_top (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    (hj : x.J.coeff s.jGrade = 1) :
    (monicBack s q x).coeff s.jGrade = 1 := by
  rw [monicBack,coeff_C_mul,backward_top hs hq hx hj,inv_mul_cancel₀ (rho_ne hq hx)]

theorem factorAndBack : FactorAndBack := by
  intro d hd _ q x hq hn
  dsimp only
  intro i
  have hx := hn.1.1 i
  have he := j_grade hd
  have hj : (x i).J.coeff (layout d).jGrade = 1 := he.symm ▸ (hn.2 i).2.2.1
  have ht := backward_top (valid hd) hq hx hj
  obtain ⟨hb,hg⟩ := backward_grade (valid hd) hq hx
  rw [he] at ht hg
  exact ⟨factor_with_high hd hq hx,hb,ht,rho_ne hq hx,hg⟩

end CriticalFeedback.Dilation.Centered
