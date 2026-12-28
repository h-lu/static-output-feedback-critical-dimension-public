module

public import Solution.DividedDifference

/-! # The exact remainder on division by any polynomial factor -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {F : Type} [Field F] {N : Moments F a} {U V : Polynomial F}

theorem tail_add (p q : Polynomial F) (k : ℕ) :
    coeffTail (p+q) k = coeffTail p k+coeffTail q k := by
  ext;rw [coeff_tail,coeff_add,coeff_add,coeff_tail,coeff_tail]

theorem piStar_add (a : ℕ) (N : Moments F a) (p q : Polynomial F) :
    piStar a N (p+q) = piStar a N p+piStar a N q := by
  ext i
  rw [coeff_add,piStar_coeff,piStar_coeff,piStar_coeff,tail_add]
  change -momMap a N (_+_) = -momMap a N _ + -momMap a N _
  rw [map_add,neg_add]

theorem piStar_C_mul (a : ℕ) (N : Moments F a) (c : F) (p : Polynomial F) :
    piStar a N (C c*p) = C c*piStar a N p := by
  have ht (k : ℕ) : coeffTail (C c*p) k = C c*coeffTail p k := by
    ext;rw [coeff_tail,coeff_C_mul,coeff_C_mul,coeff_tail]
  ext
  rw [piStar_coeff,ht,mom_scale,coeff_C_mul,piStar_coeff,mul_neg]

theorem piStar_X_mul (a : ℕ) (N : Moments F a) (p : Polynomial F) :
    piStar a N (X*p) = X*piStar a N p - C (applyMom a N p) := by
  ext i
  cases i with
  | zero =>
    have h : coeffTail (X*p) 0 = p := by ext;rw [coeff_tail,coeff_X_mul]
    rw [piStar_coeff,h,coeff_sub,coeff_X_mul_zero,coeff_C_zero,zero_sub]
  | succ i =>
    have h : coeffTail (X*p) (i+1) = coeffTail p i := by
      ext k
      rw [coeff_tail,coeff_X_mul,coeff_tail,add_assoc]
    rw [piStar_coeff,h,coeff_sub,coeff_X_mul,coeff_C_succ,sub_zero,piStar_coeff]

theorem piStar_product_coeff (a : ℕ) (N : Moments F a) (U V : Polynomial F) (k : ℕ) :
    (piStar a N (U*V)-U*piStar a N V).coeff k =
      -applyMom a N (coeffTail U k * V) := by
  induction U using Polynomial.induction_on generalizing k with
  | C b =>
    rw [piStar_C_mul,sub_self,coeff_zero,tail_zero (by simp),zero_mul]
    exact (by simp [applyMom])
  | add p q hp hq =>
    rw [add_mul,piStar_add,add_mul,add_sub_add_comm,coeff_add,hp,hq,tail_add,add_mul]
    change -momMap a N _ + -momMap a N _ = -momMap a N (_+_)
    rw [map_add,neg_add]
  | monomial n b ih =>
    generalize hp : C b*X^n = p at ih
    rw [pow_succ',mul_left_comm,hp,mul_assoc,piStar_X_mul,mul_assoc,
      sub_right_comm,← mul_sub]
    cases k with
    | zero =>
      have ht : coeffTail (X*p) 0 = p := by ext;rw [coeff_tail,coeff_X_mul]
      rw [coeff_sub,coeff_X_mul_zero,coeff_C_zero,zero_sub,ht]
    | succ i =>
      have ht : coeffTail (X*p) (i+1) = coeffTail p i := by
        ext
        rw [coeff_tail,coeff_X_mul,coeff_tail,add_assoc]
      rw [coeff_sub,coeff_X_mul,coeff_C_succ,sub_zero,ht,ih]

theorem piStar_cancel (hd : U ∣ piStar a N (U*V)) :
    piStar a N (U*V) = U*piStar a N V := by
  by_contra h
  have ht := natDegree_le_of_dvd (dvd_sub hd (dvd_mul_right U (piStar a N V))) (sub_ne_zero.mpr h)
  have hk := piStar_product_coeff a N U V (piStar a N (U*V)-U*piStar a N V).natDegree
  rw [coeff_natDegree,tail_zero ht,zero_mul,show applyMom a N 0 = 0 from map_zero (momMap a N),
    neg_zero] at hk
  exact (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr h)) hk

end CriticalFeedback.Reflection
