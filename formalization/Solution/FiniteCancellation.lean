module

public import Solution.FiniteCorrection

/-! # Vanishing of the correction residues at both sets of nodes -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
variable {J' a b : ℕ} {D : Nodes J'} {p c u W₀ : RPoly} {f Z : RF} {lam x t : ℝ}
  {e : Grades} {U P : Row}

theorem eval_move (P : Row) (x lam : ℝ) : evalRow (moveRow lam P) x = evalRow P (lam*x) := by
  funext j
  simp only [evalRow,moveRow,Function.comp_apply,dilate,eval_comp,eval_mul,eval_C,eval_X]

theorem eval_dot (P Q : Row) (x : ℝ) :
    (dot P Q).eval x = dot (evalRow P x) (evalRow Q x) :=
  map_dot P Q (evalRingHom x)

theorem rowValue_dot (hf : Val x f t) (P U : Row) (y : ℝ) :
    dot (rowValue (fun j => f * embed (U j)) x) (evalRow P y) =
      t * dot (evalRow U x) (evalRow P y) := by
  simp only [dot,rowValue,evalRow,mul_sum]
  exact sum_congr rfl fun j _ => by rw [(hf.mul (Val.poly x (U j))).actual,mul_assoc]

theorem first_dot (hl : lam ≠ 0) (hp : rowBound b P) (hc : common lam P e c U W₀)
    (hf : Val (lam*x) f t) :
    dot (rowValue (fun j => f * embed (U j)) (lam*x)) (evalRow P x) =
      t * (x^2*c.eval x*W₀.eval x/lam) := by
  rw [rowValue_dot hf,← eval_move U x lam,← eval_dot]
  congr 1
  rw [eq_div_iff hl,mul_comm,← eval_C (R := ℝ) (x := x) (a := lam),← eval_mul,eval_C,
    (common_dots hl hp hc).2,eval_mul,eval_mul,eval_pow,eval_X]

theorem second_dot (hl : lam ≠ 0) (hp : rowBound b P) (hc : common lam P e c U W₀)
    (hf : Val (x/lam) f t) :
    dot (rowValue (fun j => f * embed (U j)) (x/lam)) (evalRow P (lam*x)) =
      t * ((x/lam)^2*c.eval x*W₀.eval (x/lam)) := by
  rw [rowValue_dot hf,show lam*x = lam^2*(x/lam) by field_simp,
    ← eval_move,← eval_dot,(common_dots hl hp hc).1,eval_mul,eval_mul,eval_pow,
    eval_X,dilate,eval_comp,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ hl]

theorem first_residue (hd : Valid a D) (hl : lam < 0) (hp : p ≠ 0)
    (hu : embed u = f - r₀ D * embed (c * p * dilate lam⁻¹ p))
    (hb : rowBound b P) (hc : common lam P e c U W₀) (i : Fin J') :
    Res (D.z i) (finiteDiff lam f u W₀ p)
      (-(-D.ξ i * p.eval (D.z i/lam) *
        dot (rowValue (fun j => f * embed (U j)) (lam*D.z i)) (evalRow P (D.z i)) / D.z i)) := by
  have hneg : lam * D.z i < 0 := mul_neg_of_neg_of_pos hl (hd.pos i)
  have hf := neg_val hd (rf_den hu) hneg
  have hr := neg_val hd (r₀_den D) hneg
  have hz := (hd.pos i).ne'
  have h := (((r₀_res hd i).left (Val.poly _ (c*dilate lam⁻¹ p))).mul hf.stretch_at).add
    (Res.of_val ((Val.poly _ (u*dilate lam c*dilate lam p)).mul hr.stretch_at))
  have ht := h.left ((Val.poly _ W₀).div (Val.real _ lam) hl.ne)
  rw [(diff_expansions hl.ne hp hu).1,first_dot hl.ne hb hc hf]
  convert ht using 1
  simp only [eval_mul,dilate,eval_comp,eval_C,eval_X,inv_mul_eq_div]
  field_simp
  ring

theorem second_residue (hd : Valid a D) (hl : lam < 0) (hp : p ≠ 0)
    (hu : embed u = f - r₀ D * embed (c * p * dilate lam⁻¹ p))
    (hb : rowBound b P) (hc : common lam P e c U W₀) (i : Fin J') :
    Res (D.z i/lam) (finiteDiff lam f u W₀ p)
      (-(-D.ξ i * p.eval (D.z i) *
        dot (rowValue (fun j => f * embed (U j)) (D.z i/lam)) (evalRow P (lam*D.z i)) / D.z i)) := by
  have hf := neg_val hd (rf_den hu) (hd.neg_div hl i)
  have hr := neg_val hd (r₀_den D) (hd.neg_div hl i)
  have hz := (hd.pos i).ne'
  have hs : Res (lam*(D.z i/lam)) (r₀ D) (D.ξ i*D.z i) := by
    rw [mul_div_cancel₀ _ hl.ne]
    exact r₀_res hd i
  have h := (Res.of_val (((Val.poly _ (c*dilate lam⁻¹ p)).mul hr).mul (Val.poly _ (dilate lam u)))).add
    ((hs.stretch_at hl.ne).left ((Val.poly _ (dilate lam c*dilate lam p)).mul hf))
  have ht := h.left ((Val.poly _ W₀).div (Val.real _ lam) hl.ne)
  rw [(diff_expansions hl.ne hp hu).2,second_dot hl.ne hb hc hf]
  convert ht using 1
  simp only [eval_mul,dilate,eval_comp,eval_C,eval_X,mul_div_cancel₀ _ hl.ne]
  field_simp
  ring

end CriticalFeedback.Reflection
