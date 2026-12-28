module

public import Solution.StrictOdd
public import Solution.EvenHigh

/-! # Rigidity of every normalized finite limit -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem FiniteData.ok.odd_impossible (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Odd e.ℓ) : False := by
  have hl₀ := (simpleCases _ _ _ ha hg hl).1 he
  have ht := (degreeErrors _ _ _ ha hg hl).2.2.2.2
  have hd : l.δ a e = 3 := by omega
  let j := (e.p₀ a+1)/2
  have hj : 1 ≤ j := by have := (hg.basis_bounds ha).1;unfold j;omega
  obtain ⟨c,F,Z,_,hy,hz,_,_,hZ,hF,_,_,b,B,D,hb,hη,hb',hD⟩ :=
    hl.odd_full ha hg he hd (j := j) (hg.p_odd ha he)
  have hn := leadingCoeff_ne_zero.mpr (degreeErrors _ _ _ ha hg hl).2.2.1
  obtain ⟨t,ht⟩ := hl.odd_root ha hg (by omega)
  have hr : l.G*(C c*l.core.w) = C l.η.leadingCoeff*oddRhs j (μ a) F Z b B D := by
    rw [oddRhs,← hy,← hz,mul_left_comm l.G,hl.2.2.2,l.D_eq,
      mul_add (C l.η.leadingCoeff),← mul_assoc (C l.η.leadingCoeff) (C b),← map_mul,hb,
      mul_div_cancel₀ _ hn,← mul_assoc (C l.η.leadingCoeff),← hη]
    ring
  have hr' := odd_at_root (C c*l.core.w) ht
  change (oddPart (l.G*(C c*l.core.w))).eval (t^2) = 0 at hr'
  rw [hr,oddPart_C_mul,eval_mul,eval_C,hb',hD,strict_eval hj hZ hF (sq_nonneg t)] at hr'
  obtain ⟨hp,hq⟩ := S_prev (sq_nonneg t) hj
  exact (mul_pos (S_above (sq_nonneg t) j).1
    (strict_positive (mu_three ha) hZ hF (sq_nonneg t) hp.le hq.le B)).ne'
    ((mul_eq_zero.mp hr').resolve_left hn)

theorem rigidity : Rigidity := by
  intro a e l ha hg hl
  exact hl.even_rigid ha hg (Nat.not_odd_iff_even.mp (hl.odd_impossible ha hg))

end CriticalFeedback.Reflection
