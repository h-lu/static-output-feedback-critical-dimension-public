module

public import Solution.NormalMomentTest

/-! # Orthogonality at the reflection parameter -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {κ : ℝ} {f g U V : Row}

theorem EQ_zero (ha : 1 ≤ a) {F G : RPoly} (hf : F.natDegree ≤ d a)
    (he : Q a * F - E a * G = 0) : F = 0 ∧ G = 0 := by
  have hz : F = 0 := by
    by_contra hn
    have hd := natDegree_le_of_dvd ((EQ_coprime ha).dvd_of_dvd_mul_left
      (show E a ∣ Q a * F from ⟨G,sub_eq_zero.mp he⟩)) hn
    rw [E_degree ha] at hd
    exact (sizes ha).2.2.2.2.2.2.not_ge (hd.trans hf)
  rw [hz,mul_zero,zero_sub,neg_eq_zero] at he
  exact ⟨hz,(mul_eq_zero.mp he).resolve_left (E_ne ha)⟩

theorem EQ_equal (ha : 1 ≤ a) {F G P T : RPoly} (hf : F.natDegree ≤ d a)
    (hp : P.natDegree ≤ d a) (he : Q a*F-E a*G = Q a*P-E a*T) : F = P ∧ G = T := by
  have ht := EQ_zero ha (F := F-P) (G := G-T)
    ((natDegree_sub_le _ _).trans (max_le hf hp)) (by linear_combination he)
  exact ⟨sub_eq_zero.mp ht.1,sub_eq_zero.mp ht.2⟩

theorem rhs_ne (ha : 1 ≤ a) (hp : PairFrame a f g) {lam : ℝ} (hl : lam ≠ 0) :
    normalRhs a lam f g ≠ 0 := by
  intro h
  have hd := gradeV_nat.mp (move_grade (gradeV_nat.mpr hp.1) lam)
  have he (j : Fin 3) : dilHom lam (f j) = 0 ∧ dilHom lam (g j) = 0 :=
    EQ_zero ha (hd j) (congrFun h j)
  have hf : f = 0 := funext fun j => by change f j = 0;rw [← dilHom_inv hl (f j),(he j).1,map_zero]
  have hg : g = 0 := funext fun j => by change g j = 0;rw [← dilHom_inv hl (g j),(he j).2,map_zero]
  exact one_ne_zero (hp.2.2 1 (by simp [hf,dot]) (by simp [hg,dot]))

theorem perp_of_cross (h : cross U V = 0) (hf : dot U f = 0) (hu : U ≠ 0) :
    dot V f = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  apply mul_left_cancel₀ (show U i ≠ 0 from hi)
  rw [mul_zero,← mul_zero (V i),← hf]
  simp only [dot,mul_sum,← mul_assoc]
  exact sum_congr rfl fun j _ => by rw [cross_entry U V h]

theorem reflection_twice (U : Row) : moveRow (-1) (moveRow (-1) U) = U := by
  funext j
  change dilHom (-1) (dilHom (-1) (U j)) = U j
  rw [dilHom_mul,neg_mul_neg,one_mul,dilHom_one]

theorem dilHat (j : ℕ) : dilHom (-1) (hat j) = hat j := by
  simp [hat,dilHom_def,dilate,comp_assoc,add_comp,pow_comp]

theorem reflected_pair (ha : 1 ≤ a) (hf : rowBound (d a) f)
    (hn : NormalEquation a (-1) f g U κ) (hk : κ ≠ 0) :
    moveRow (-1) f = f ∧ moveRow (-1) g = g := by
  have hd := gradeV_nat.mp (move_grade (gradeV_nat.mpr hf) (-1))
  have he (j : Fin 3) : moveRow (-1) f j = f j ∧ moveRow (-1) g j = g j := by
    apply EQ_equal ha (hd j) (hf j)
    have ht := congrArg (dilHom (-1)) (hn.2.2 j)
    rw [show dilHom (-1) (cross U (moveRow (-1) U) j) =
        moveRow (-1) (cross U (moveRow (-1) U)) j from rfl,
      cross_move,reflection_twice,cross_swap,Pi.neg_apply,hn.2.2 j] at ht
    have hq : dilHom (-1) (Q a) = Q a := dilHat _
    have hE : dilHom (-1) (E a) = E a := dilHat _
    change -(X * C κ * (Q a * dilHom (-1) (f j) - E a * dilHom (-1) (g j))) =
      dilHom (-1) (X * C κ * (Q a * dilHom (-1) (f j) - E a * dilHom (-1) (g j))) at ht
    simp only [map_mul,map_sub,dilHom_C,dilHom_X,hq,hE,dilHom_mul,neg_neg,one_mul,
      dilHom_one,map_neg,map_one,neg_mul,neg_inj] at ht
    exact mul_left_cancel₀ (mul_ne_zero X_ne_zero (C_ne_zero.mpr hk)) ht
  exact ⟨funext fun j => (he j).1,funext fun j => (he j).2⟩

theorem reflect_perp (ha : 1 ≤ a) (hf : rowBound (d a) f)
    (hn : NormalEquation a (-1) f g U κ) (hu : U ≠ 0) :
    dot (moveRow (-1) U) f = 0 ∧ dot (moveRow (-1) U) g = 0 := by
  by_cases hk : κ = 0
  · have h : cross U (moveRow (-1) U) = 0 := funext fun j => by simp [hn.2.2,hk]
    exact ⟨perp_of_cross h hn.1 hu,perp_of_cross h hn.2.1 hu⟩
  obtain ⟨h₁,h₂⟩ := reflected_pair ha hf hn hk
  have he (D : Row) (hz : dot U D = 0) (hD : moveRow (-1) D = D) :
      dot (moveRow (-1) U) D = 0 := by
    rw [← hD,show dot (moveRow (-1) U) (moveRow (-1) D) = dilHom (-1) (dot U D) from
      (map_dot U D (dilHom (-1))).symm,hz,map_zero]
  exact ⟨he _ hn.1 h₁,he _ hn.2.1 h₂⟩

theorem even_dot (U f : Row) :
    evenPart (dot U f) = dot (evenPart ∘ U) (evenPart ∘ f) +
      X * dot (oddPart ∘ U) (oddPart ∘ f) := by
  simp only [dot,evenPart_sum,evenPart_mul,sum_add_distrib,mul_sum,Function.comp_apply]

theorem odd_dot (U f : Row) :
    oddPart (dot U f) = dot (evenPart ∘ U) (oddPart ∘ f) +
      dot (oddPart ∘ U) (evenPart ∘ f) := by
  simp only [dot,oddPart_sum,oddPart_mul,sum_add_distrib,Function.comp_apply]

theorem split_perp (hf : dot U f = 0) (hr : dot (moveRow (-1) U) f = 0) :
    (dot (evenPart ∘ U) (evenPart ∘ f) = 0 ∧ dot (oddPart ∘ U) (evenPart ∘ f) = 0) ∧
    (dot (evenPart ∘ U) (oddPart ∘ f) = 0 ∧ dot (oddPart ∘ U) (oddPart ∘ f) = 0) := by
  have he : evenPart ∘ moveRow (-1) U = evenPart ∘ U := by
    funext j
    change evenPart (dilHom (-1) (U j)) = _
    simp [even_dil]
  have ho : oddPart ∘ moveRow (-1) U = -(oddPart ∘ U) := by
    funext j
    change oddPart (dilHom (-1) (U j)) = _
    simp [odd_dil]
  have h₁ := congrArg evenPart hf
  have h₂ := congrArg oddPart hf
  have h₃ := congrArg evenPart hr
  have h₄ := congrArg oddPart hr
  have hneg (v w : Row) : dot (-v) w = -dot v w := by simp [dot]
  rw [even_dot,evenPart_zero] at h₁
  rw [odd_dot,oddPart_zero] at h₂
  rw [even_dot,he,ho,hneg,evenPart_zero] at h₃
  rw [odd_dot,he,ho,hneg,oddPart_zero] at h₄
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply mul_left_cancel₀ (two_ne_zero (α := RPoly));linear_combination h₁ + h₃
  · apply mul_left_cancel₀ (two_ne_zero (α := RPoly));linear_combination h₂ - h₄
  · apply mul_left_cancel₀ (two_ne_zero (α := RPoly));linear_combination h₂ + h₄
  · apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := RPoly)) X_ne_zero)
    linear_combination h₁ - h₃

end CriticalFeedback.Reflection
