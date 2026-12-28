module

public import Solution.HighProjection
public import Mathlib.FieldTheory.IsRealClosed.Real

/-! # Real linear factors and the moment in the odd case -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem meet_real_factor (p : RPoly) (t : ℝ) : meetSq p ≤ meetSq ((X-C t)*p) := by
  rw [← sub_nonneg,meetSq,meetSq,← meet_sub]
  have h : (X-C t)*p*negArg ((X-C t)*p)-p*negArg p =
      sqSub (C (t^2)-X-1)*(p*negArg p) := by
    rw [negArg_mul,negArg_sub,negArg_X,negArg_C,sqSub_sub,sqSub_sub,sqSub_C,sqSub_X,
      sqSub_one,map_pow]
    ring
  rw [h]
  apply meet_nonneg
  intro u hu
  rw [evenPart_mul,evenPart_sqSub,oddPart_sqSub,zero_mul,mul_zero,add_zero,
    eval_mul,eval_sub,eval_sub,eval_C,eval_X,eval_one]
  exact mul_nonneg (by nlinarith [hu.2,sq_nonneg t]) (integrand_nonneg p (by linarith [hu.2]))

theorem FiniteData.ok.odd_root (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) : ∃ t : ℝ, l.u.IsRoot t :=
  IsRealClosed.exists_isRoot_of_odd_natDegree (by rw [(hl.high ha hg hd).1];exact e.R_odd)

theorem FiniteData.ok.odd_min (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) {j : ℕ} (hj : 2*j = e.p₀ a+1) :
    Astar (j-1) ≤ meetSq (l.u*l.core.w)/(l.u.leadingCoeff*l.core.w.leadingCoeff)^2 := by
  obtain ⟨t,ht⟩ := hl.odd_root ha hg hd
  obtain ⟨p,hp⟩ := dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr ht) l.core.w
  have hn := mul_ne_zero hl.u_ne hl.w_ne
  have hc := hl.uw_degree ha hg hd
  rw [hp] at hn hc
  have hm := right_ne_zero_of_mul hn
  rw [natDegree_mul (monic_X_sub_C _).ne_zero hm,natDegree_X_sub_C] at hc
  rw [← leadingCoeff_mul,hp,leadingCoeff_mul,(monic_X_sub_C _).leadingCoeff,one_mul]
  exact (norm_min hm (by omega : p.natDegree = 2*(j-1)+1)).trans
    (div_le_div_of_nonneg_right (meet_real_factor p t) (sq_nonneg _))

theorem FiniteData.ok.odd_norm (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : l.δ a e = 3) {j : ℕ} (hj : 2*j = e.p₀ a+1) {x y q : ℝ}
    (hz : l.Z a = affine x y*hat (j-1) + C q*hat j) :
    meetSq (l.u*l.core.w) = y*l.η.leadingCoeff*l.core.w.leadingCoeff := by
  have hb := (hg.basis_bounds ha).1
  have ht := hl.test_degree ha hg (by omega)
  have hu : Odd e.j := by
    have h := hg.pR ha
    have := Nat.odd_iff.mp e.R_odd
    rw [Nat.odd_iff];omega
  have hp : l.test.natDegree = 2*(j-1)-1 := by omega
  have hg₀ : l.test.natDegree < 2*(j-1) := by omega
  have hg₁ : l.test.natDegree < 2*j := by omega
  have he (d : ℕ) (hh : l.test.natDegree < 2*d) : meet (l.test*hat d) = 0 := by
    rw [meet_hat hh.le,coeff_eq_zero_of_natDegree_lt hh]
  rw [hl.projection ha hg hd,hz,affine,add_mul,mul_assoc (C y)]
  simp only [mul_add,meet_add,mul_left_comm l.test (C _),meet_scale,he (j-1) hg₀,
    he j hg₁,meet_X_hat (by omega : 1 ≤ j-1) hp.le,← hp,coeff_natDegree,
    hl.test_leading ha hg (by omega),hu.neg_one_pow]
  ring

end CriticalFeedback.Reflection
