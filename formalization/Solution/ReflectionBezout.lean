module

public import Solution.PairCoordinates
public import Solution.ChebMoments

/-! # Exact Bézout coordinates for bounded-degree pairs -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Reflection
variable {a : ℕ}

theorem S_three (i : ℕ) : 0 < (S i).eval 3 ∧ (S i).eval 3 < (S (i+1)).eval 3 := by
  induction i with
  | zero => norm_num [S]
  | succ i ih =>
    rw [show S (i+1+1) = X*S (i+1)-S i from rfl, eval_sub,eval_mul,eval_X]
    constructor <;> linarith [ih.1,ih.2]

theorem mu_pos (a : ℕ) : 0 < μ a := (S_three _).1

theorem S_det (i : ℕ) : S (i+1)^2 - S i * S (i+2) = 1 := by
  induction i with
  | zero => simp [S];ring
  | succ i ih =>
    rw [show S (i+1+2) = X*S (i+2)-S (i+1) from rfl]
    have ht : S (i+2) = X*S (i+1)-S i := rfl
    linear_combination ih + S (i+2)*ht

theorem hat_degree (i : ℕ) : (hat i).natDegree = i*2 := by
  rw [hat,natDegree_comp,(S_shape i).2,← C_ofNat 3,natDegree_X_pow_add_C]

theorem hat_det (ha : 1 ≤ a) : Q a ^ 2 - hat (L a-2) * E a = 1 := by
  have h := congrArg (fun f : RPoly => f.comp (X^2+3)) (S_det (L a-2))
  have hl := (sizes ha).2.2.2.2.2.1
  simpa only [Q,E,hat,sub_comp,pow_comp,mul_comp,one_comp,show L a-2+1 = L a-1 by omega,
    show L a-2+2 = L a by omega] using h

theorem AB_identity (ha : 1 ≤ a) : A a * E a + B a * Q a = 1 := by
  rw [A,B]
  linear_combination hat_det ha

theorem AB_coprime (ha : 1 ≤ a) : IsCoprime (A a) (B a) :=
  ⟨E a,Q a,by rw [mul_comm (E a),mul_comm (Q a),AB_identity ha]⟩

theorem EQ_coprime (ha : 1 ≤ a) : IsCoprime (E a) (Q a) :=
  ⟨A a,B a,AB_identity ha⟩

theorem E_degree (ha : 1 ≤ a) : (E a).natDegree = r a := by
  rw [E,hat_degree];have := (sizes ha).2.2.2.1; omega

theorem Q_degree (ha : 1 ≤ a) : (Q a).natDegree = r a - 2 := by
  rw [Q,hat_degree];have := (sizes ha).2.2.2.1; omega

theorem E_ne (ha : 1 ≤ a) : E a ≠ 0 := by
  intro h
  have he := E_degree ha
  rw [h,natDegree_zero] at he
  have := (sizes ha).2.2.2.2.2.2
  omega

theorem B_degree (ha : 1 ≤ a) : (B a).natDegree = r a + 1 := by
  rw [B,mul_assoc]
  have he : (C (μ a) * (X * E a)).natDegree = r a+1 := by
    rw [natDegree_C_mul (mu_pos a).ne',natDegree_X_mul (E_ne ha),E_degree ha]
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [Q_degree ha,he];omega),he]

theorem B_ne (ha : 1 ≤ a) : B a ≠ 0 := by
  intro h
  have he := B_degree ha
  rw [h,natDegree_zero] at he
  omega

theorem A_degree_le (ha : 1 ≤ a) : (A a).natDegree ≤ r a-1 := by
  obtain ⟨_,_,_,ht,_,hl,_⟩ := sizes ha
  rw [A,mul_assoc]
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans
    (natDegree_mul_le.trans ?_)))
  · rw [natDegree_neg,hat_degree];omega
  rw [natDegree_X,Q_degree ha];omega

theorem AB_inj (ha : 1 ≤ a) {f g u v : RPoly}
    (hf : f.natDegree ≤ r a) (hu : u.natDegree ≤ r a)
    (h : A a * f + B a * g = A a * u + B a * v) : f = u ∧ g = v := by
  have hd : B a ∣ f-u :=
    (AB_coprime ha).symm.dvd_of_dvd_mul_left ⟨v-g,by linear_combination h⟩
  have he : f = u := by
    by_contra hn
    have ht := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
    rw [B_degree ha] at ht
    have := natDegree_sub_le_of_le hf hu
    omega
  rw [he] at h
  exact ⟨he,mul_left_cancel₀ (B_ne ha) (add_left_cancel h)⟩

theorem bezout : Bezout := by
  intro a ha
  refine ⟨AB_identity ha,AB_coprime ha,E_degree ha,Q_degree ha,B_degree ha,fun f hf => ?_⟩
  let x := E a * f % B a
  let y := Q a * f + A a * (E a * f / B a)
  have hx : x.natDegree ≤ r a := by
    have he := natDegree_mod_lt (E a*f) (show (B a).natDegree ≠ 0 by rw [B_degree ha];omega)
    rw [B_degree ha] at he
    exact Nat.le_of_lt_succ he
  have he : A a * x + B a * y = f := by
    unfold x y
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    linear_combination f * AB_identity ha
  have hy : y.natDegree ≤ r a := by
    by_cases hz : y = 0
    · simp [hz]
    have ht := natDegree_sub_le_of_le hf
      (natDegree_mul_le.trans (Nat.add_le_add (A_degree_le ha) hx))
    rw [show f - A a*x = B a*y from by linear_combination -he,
      natDegree_mul (B_ne ha) hz,B_degree ha,(sizes ha).2.1] at ht
    omega
  exact ⟨(x,y),⟨hx,hy,he⟩,fun Z hZ => Prod.ext_iff.mpr
    (AB_inj ha hZ.1 hx (hZ.2.2.trans he.symm))⟩

end CriticalFeedback.Reflection
