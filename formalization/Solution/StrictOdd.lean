module

public import Solution.StrictInequality

/-! # The odd part on the nonnegative real axis, including the origin -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem evenPart_C (x : ℝ) : evenPart (C x) = C x := by rw [← sqSub_C,evenPart_sqSub,sqSub_C]
theorem oddPart_C (x : ℝ) : oddPart (C x) = 0 := by rw [← sqSub_C,oddPart_sqSub]
theorem evenPart_X : evenPart X = 0 := by simpa using evenPart_X_sqSub 1
theorem oddPart_X : oddPart X = 1 := by simpa using oddPart_X_sqSub 1

theorem S_above {v : ℝ} (hv : 0 ≤ v) (j : ℕ) : 0 < (S j).eval (v+3) ∧
    (S j).eval (v+3) < (S (j+1)).eval (v+3) := by
  induction j with
  | zero => simp [S];linarith
  | succ j ih =>
    rw [show S (j+1+1) = X*S (j+1)-S j from rfl,eval_sub,eval_mul,eval_X]
    have h := ih.1.trans ih.2
    exact ⟨h,by nlinarith [ih.2,mul_nonneg hv h.le]⟩

theorem S_prev {v : ℝ} (hv : 0 ≤ v) {j : ℕ} (hj : 1 ≤ j) :
    0 < (S (j-1)).eval (v+3)/(S j).eval (v+3) ∧
    (S (j-1)).eval (v+3)/(S j).eval (v+3) < 1 := by
  obtain ⟨hp,hq⟩ := S_above hv (j-1)
  rw [Nat.sub_add_cancel hj] at hq
  exact ⟨div_pos hp (hp.trans hq),(div_lt_one (hp.trans hq)).mpr hq⟩

@[expose] def oddRhs (j : ℕ) (m F Z b B D : ℝ) : RPoly :=
  C b*oddY j m F Z + quad B D*(C m*X*oddY j m F Z-oddZ j m F Z)

theorem odd_rhs_eval (j : ℕ) (m F Z b B D v : ℝ) :
    let r := (S (j-1)).eval (v+3)
    let s := (S j).eval (v+3)
    let n := (S (j+1)).eval (v+3)
    (oddPart (oddRhs j m F Z b B D)).eval v =
      b*(-m*Z*s) + (v+D)*(m*(F*s+n)+m*Z*r) + B*(m*v*(-m*Z*s)-(F*r+s)) := by
  simp only [oddRhs,quad,oddY,oddZ,oddF,hat_sq,← sqSub_X,oddPart_add,oddPart_sub,
    evenPart_add,evenPart_sub,oddPart_mul,evenPart_mul,
    oddPart_sqSub,evenPart_sqSub,oddPart_X,evenPart_X,oddPart_C,evenPart_C,
    translated,eval_comp,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_ofNat,eval_zero,eval_one]
  ring

theorem strict_eval {j : ℕ} {m F Z v : ℝ} (hj : 1 ≤ j) (hz : 5/2 < Z)
    (hf : F = m^2*Z*(Z-1)) (hv : 0 ≤ v) (B : ℝ) :
    (oddPart (oddRhs j m F Z (-oddK F Z/Z) B (B^2-m*B+3))).eval v =
      (S j).eval (v+3)*strictExpr m F Z B ((S (j-1)).eval (v+3)/(S j).eval (v+3)) v := by
  have hs := (S_above hv j).1
  have hw : 0 < Z-1 := by linarith
  have hp : 0 < Z := by linarith
  have he : S (j+1) = X*S j-S (j-1) := by
    obtain _|j := j
    · omega
    rfl
  rw [odd_rhs_eval,he,eval_sub,eval_mul,eval_X,hf,strictExpr,oddK]
  field_simp
  ring

theorem odd_at_root {u : RPoly} (w : RPoly) {t : ℝ} (ht : u.eval t = 0) :
    (oddPart (u*negArg u*w)).eval (t^2) = 0 := by
  have he : ((evenPart u)^2-X*(oddPart u)^2).eval (t^2) = 0 := by
    have h : (u*negArg u).eval t = 0 := by rw [eval_mul,ht,zero_mul]
    rwa [even_norm,sqSub,eval_comp,eval_pow,eval_X] at h
  rw [even_norm,oddPart_mul,oddPart_sqSub,evenPart_sqSub,zero_mul,add_zero,eval_mul,he,zero_mul]

theorem strictOdd : StrictOdd := by
  refine ⟨fun _ _ _ _ _ _ hm hz hf hv hθ hθ' => strict_positive hm hz hf hv hθ hθ' _,
    ?_,fun _ _ _ ht => odd_at_root _ ht⟩
  intro j m F Z B v hj _ hz hf hv
  exact ⟨(S_prev hv hj).1,(S_prev hv hj).2,strict_eval hj hz hf hv B⟩

end CriticalFeedback.Reflection
