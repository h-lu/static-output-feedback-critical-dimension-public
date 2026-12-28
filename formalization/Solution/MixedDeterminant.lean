module

public import Solution.SimpleCases

/-! # Odd reflected determinants, degree bounds and separation of the leading row -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem negArg_leading (p : RPoly) :
    (negArg p).leadingCoeff = p.leadingCoeff * (-1)^p.natDegree := by
  rw [negArg,leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X]

theorem reflected_odd {p q : RPoly} (hn : reflectionDet p q ≠ 0) :
    Odd (reflectionDet p q).natDegree := by
  have h : negArg (reflectionDet p q) = -reflectionDet p q := by
    simp only [reflectionDet,negArg_sub,negArg_mul,negArg_negArg]
    ring
  by_contra he
  have he' := Nat.not_odd_iff_even.mp he
  have hc := congrArg leadingCoeff h
  rw [negArg_leading,he'.neg_one_pow,mul_one,leadingCoeff_neg] at hc
  exact (leadingCoeff_ne_zero.mpr hn) (by linarith)

theorem reflected_degree (p q : RPoly) :
    (reflectionDet p q).natDegree ≤ p.natDegree+q.natDegree :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by rw [negArg_degree]))
    (natDegree_mul_le.trans (by rw [negArg_degree,add_comm])))

theorem FiniteData.det_zero {p q : RPoly} {j : ℕ} (hj : 1 ≤ j)
    (hl : l.ok a e) {w : RPoly} (hw : l.G*w = p*hat j + q*hat (j-1))
    (hd : p.natDegree+q.natDegree ≤ 2*l.u.natDegree) : reflectionDet p q = 0 := by
  by_contra hn
  have he : l.G ∣ reflectionDet p q := reflectedDivisibility _ _ _ _ _ hj hw
  have ht := natDegree_le_of_dvd he hn
  rw [hl.G_degree] at ht
  have hb := (reflected_degree p q).trans hd
  have h := Nat.odd_iff.mp (reflected_odd hn)
  omega

theorem affine_degree (x y : ℝ) : (affine x y).natDegree ≤ 1 := by
  rw [affine]
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))

theorem scaled_degree (b : ℝ) (y h L : RPoly) {i k : ℕ} (hy : y.natDegree ≤ i)
    (hL : L.natDegree ≤ i) (hh : h.natDegree ≤ k) :
    (C b*y+h*L).natDegree ≤ k+i :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega))
    (natDegree_mul_le.trans (Nat.add_le_add hh hL)))

theorem mix_degree {b : ℝ} {u v p q h : RPoly}
    (hh : h ≠ 0) (hm : reflectionDet (C b*u+h*p) (C b*v+h*q) = 0)
    (hu : u.natDegree+v.natDegree ≤ 3)
    (hp : u.natDegree+q.natDegree ≤ 3) (hq : v.natDegree+p.natDegree ≤ 3)
    (hn : reflectionDet p q ≠ 0) : h.natDegree+(reflectionDet p q).natDegree ≤ 3 := by
  have hi : h*negArg h*reflectionDet p q =
      C b*(h*(q*negArg u-p*negArg v) + negArg h*(v*negArg p-u*negArg q)
        - C b*reflectionDet u v) := by
    simp only [reflectionDet,negArg_mul,negArg_add,negArg_C] at hm ⊢
    linear_combination hm
  have hmixed (x y : RPoly) (hx : x.natDegree+y.natDegree ≤ 3) :
      (x*negArg y).natDegree ≤ 3 := natDegree_mul_le.trans (by rw [negArg_degree];exact hx)
  have hd : (h*negArg h*reflectionDet p q).natDegree ≤ h.natDegree+3 := by
    rw [hi]
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
      ((natDegree_C_mul_le _ _).trans ((reflected_degree u v).trans (hu.trans (by omega))))
    · exact natDegree_mul_le.trans (Nat.add_le_add_left
        ((natDegree_sub_le _ _).trans (max_le (hmixed _ _ (by omega)) (hmixed _ _ (by omega)))) _)
    exact natDegree_mul_le.trans (Nat.add_le_add (negArg_degree h).le
      ((natDegree_sub_le _ _).trans (max_le (hmixed _ _ hq) (hmixed _ _ hp))))
  have hn' := mt negArg_eq_zero.mp hh
  rw [natDegree_mul (mul_ne_zero hh hn') hn,natDegree_mul hh hn',negArg_degree] at hd
  omega

end CriticalFeedback.Reflection
