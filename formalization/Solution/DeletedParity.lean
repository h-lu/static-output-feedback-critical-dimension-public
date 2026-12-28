module

public import Solution.Insertion

/-! # Polynomiality of the extra covector and alternating evaluation on the two rows -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n π : ℕ}

theorem insert_parity (T : Form n) (Y : Vec n) (hπ : π ≤ 1) :
    part π (insertV T (sqV Y)) = insertV (mpart π T) Y := by
  funext i
  have ht := test_parity T Y (unitV i) hπ
  have he : sqV (unitV i) = unitV i := by
    funext j
    simp only [unitV,sqV,Function.comp_apply]
    split <;> simp
  rw [he,test,test,applyV_unitV,applyV_unitV] at ht
  exact ht

theorem even_X_mul (p : RPoly) : evenPart (X * p) = X * oddPart p := by
  conv_lhs => rw [parts_eq p]
  rw [mul_add,← mul_assoc X,← sq,← sqSub_X,← sqSub_mul,evenPart_add,evenPart_X_sqSub,
    evenPart_sqSub,zero_add]

theorem sqV_apply_sqV (Y Z : Vec n) :
    applyV (sqV Y) (sqV Z) = sqSub (applyV Y Z) := by
  simp only [applyV,sqV,Function.comp_apply,sqSub_sum,sqSub_mul]

namespace Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)} {T : Form (layout d).n}

theorem fullLimit.swap (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    (Y Z : Vec (layout d).n) : test T Y Z = -test T Z Y := by
  obtain ⟨q,x,hf,ht⟩ := h.actual hd hm
  have hy := vlim.const (gradeV_nat.mpr (fun i => show (Y i).natDegree ≤
    ∑ j, (Y j).natDegree from single_le_sum (f := fun j => (Y j).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  have hz := vlim.const (gradeV_nat.mpr (fun i => show (Z i).natDegree ≤
    ∑ j, (Z j).natDegree from single_le_sum (f := fun j => (Z j).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  apply (ht.test hy hz).coeffs.unique (ht.test hz hy).coeffs.neg
  refine Eventually.of_forall fun i => ?_
  dsimp only [sampleMW]
  rw [test_scaleM,test_scaleM,(hf.sample i).MW_swap (valid hd hm),mul_neg]

theorem fullLimit.divides (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    (j : Fin (layout d).n) : X^(lam d) ∣ insertV z.W₁ z.v.Bstar j := by
  rcases lam_cases hd hm with hl|hl
  · rw [hl,pow_zero];exact one_dvd _
  rw [← h.part,hl,Nat.sub_self,← insert_parity _ _ (by decide : 0 ≤ 1),pow_one]
  have hz := (insertion d hd hm _ _ _ h).2.1
  rw [show ∀ Y Z, insertV T (Y+Z) = insertV T Y + insertV T Z from fun _ _ => add_vecMul _ _ _,insert_scale,
    add_eq_zero_iff_eq_neg] at hz
  rw [hz]
  change X ∣ evenPart (-(X * insertV T (sqV z.v.Astar) j))
  rw [← mul_neg,even_X_mul]
  exact dvd_mul_right _ _

theorem fullLimit.exactZ (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    scaleV (X^(lam d)) (Z₀ d z) = insertV z.W₁ z.v.Bstar :=
  funext fun j => Xpow_div (h.divides hd hm j)

theorem fullLimit.Z_test (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    (Y : Vec (layout d).n) :
    X^(lam d) * applyV (Z₀ d z) Y =
      parity (1-lam d) (test T (sqV z.v.Bstar) (sqV Y)) := by
  rw [← scaleV_applyV,h.exactZ hd hm,test_parity _ _ _ (by omega : 1-lam d ≤ 1),h.part,test]

theorem fullLimit.D_test (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving) :
    test T (sqV z.v.Bstar) (sqV z.v.Dprev) = X * sqSub (E d) := by
  obtain ⟨_,_,_,_,_,_,_,hs,_,hr,_⟩ := reducedForms d hd hm _ _ h.second
  rw [h.swap hd hm,test,(insertion d hd hm _ _ _ h).2.2.1,applyV_comm,applyV_sub,
    applyV_comm,applyV_comm (sqV z.v.Bstar),scaleV_applyV,sqV_apply_sqV,sqV_apply_sqV,
    hs,hr,sqSub_zero,zero_sub,neg_neg]

theorem fullLimit.C_test (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    (hg : 2 ≤ (layout d).g) : test T (sqV z.v.Bstar) (sqV z.v.Cprev) = sqSub (X * E d) := by
  rw [h.swap hd hm,test,h.insertC hd hm hg,scaleV_applyV,← test,h.swap hd hm,h.D_test hd hm,
    mul_neg,neg_neg,← mul_assoc,← sq,sqSub_mul,sqSub_X]

end Move
end CriticalFeedback.Dilation
