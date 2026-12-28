module

public import Solution.FormReassembly

/-! # The leading and first variation identities for the deleted forms -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ}

theorem descend_forms {A B T : Form n} {l : ℕ} {p r : RPoly}
    (he : scaleM (C (-2)) (sqM T) =
      scaleM (sqSub p) (sqM A) + scaleM (X^l*sqSub r) (scaleM (X^l) (sqM B))) :
    scaleM (C (-2)) T = scaleM p A + scaleM (X^l*r) B := by
  ext i j : 1
  apply sqSub_injective
  change sqSub (C (-2)*T i j) = sqSub (p*A i j + X^l*r*B i j)
  have h := congrArg (fun H : Form n => H i j) he
  change C (-2)*sqSub (T i j) = sqSub p*sqSub (A i j) +
    X^l*sqSub r*(X^l*sqSub (B i j)) at h
  rw [sqSub_mul,sqSub_C,h,sqSub_add,sqSub_mul,sqSub_mul,sqSub_mul,sqSub_pow,sqSub_X,← pow_mul,
    mul_comm 2,pow_mul]
  ring

theorem first_correction (γ : ℝ) (p : RPoly) (A : Form n) :
    mpart 1 (scaleM (C γ*(X*sqSub p)) (sqM A)) = scaleM (C γ*p) A := by
  ext i j : 1
  change oddPart (C γ*(X*sqSub p)*sqSub (A i j)) = C γ*p*A i j
  rw [mul_assoc,mul_assoc X,← sqSub_mul,oddPart_C_mul,oddPart_X_sqSub,mul_assoc]

theorem second_correction (γ : ℝ) (l : ℕ) (p : RPoly) (B : Form n) :
    mpart 1 (scaleM (C γ*p) (scaleM (X^l) (sqM B))) =
      scaleM (C γ) (mpart 1 (scaleM (p*X^l) (sqM B))) := by
  ext i j : 1
  change oddPart (C γ*p*(X^l*sqSub (B i j))) = C γ*oddPart (p*X^l*sqSub (B i j))
  rw [mul_assoc,mul_assoc p,oddPart_C_mul]

theorem twoForms : TwoForms := by
  intro d hd hm γ u z hz
  obtain ⟨q,a,h⟩ := hz
  obtain ⟨hJ,hW⟩ := h.form_limits hd hm
  obtain ⟨hq,ha,hv,_,_,hJ',hW'⟩ := h
  have hq' := fun i => (ha i).valid
  have ht := limit_punctured hq hq'
  obtain ⟨hj,hw,_⟩ := target_limits hd hm γ
  have h₀ := (wedgeVariation _ _ _ _ _ hq' hq hv.1).1
  have he := h₀.unique ((hJ.mul (hj.along ht)).add (hW.mul (hw.along ht)))
    (fun i => (ha i).divided (valid hd hm))
  rw [(shapes hd hm).1,(shapes hd hm).2.1] at he
  refine ⟨descend_forms he,?_⟩
  obtain ⟨k,hk⟩ := formCorrection_limit hd hm hq (fun i => ha i) hv.1 hJ hW
  have hf := hk.unique ((hJ'.mul (Converges.constant (E d))).add
    (hW'.mul (Converges.constant (Q d)))) (fun i => (ha i).formCorrection hd hm)
  rw [first_correction,second_correction] at hf
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add] at hf
  dsimp only [Values.R,Values.S]
  rw [hf]
  abel

end CriticalFeedback.Dilation.Move
