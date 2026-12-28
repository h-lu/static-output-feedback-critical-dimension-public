module

public import Solution.TwoFactor

/-!
# Descent of the ratio and of the common factors

A Bézout identity for one nonzero pair of components factors the whole
rank-one two-by-two matrix of even and odd coefficients.
-/

public section
noncomputable section
open Polynomial

namespace CriticalFeedback

variable {f g : RPoly}

theorem Independent.left (h : Independent f g) : f ≠ 0 :=
  fun e => one_ne_zero (h 1 0 (by simp [e])).1

theorem Independent.right (h : Independent f g) : g ≠ 0 :=
  fun e => one_ne_zero (h 0 1 (by simp [e])).2

theorem Independent.symm (h : Independent f g) : Independent g f := by
  intro a b he
  exact (h b a ((add_comm _ _).trans he)).symm

theorem Independent.pos (h : Independent f g) : 1 ≤ max f.natDegree g.natDegree := by
  by_contra! hl
  have hf := eq_C_of_natDegree_eq_zero (p := f) (by omega)
  have hg := eq_C_of_natDegree_eq_zero (p := g) (by omega)
  have ht := (h (g.coeff 0) (-(f.coeff 0)) (by
    conv_lhs =>
      lhs; rhs; rw [hf]
    conv_lhs =>
      rhs; rhs; rw [hg]
    rw [map_neg]
    ring)).1
  exact h.right (hg.trans (by rw [ht, C_0]))

theorem coprime_factor {f g : RPoly} (h : f ≠ 0) :
    ∃ a F G : RPoly, a ≠ 0 ∧ IsCoprime F G ∧ f = a * F ∧ g = a * G := by
  classical
  let a := EuclideanDomain.gcd f g
  have ha : a ≠ 0 := fun he => h (EuclideanDomain.gcd_eq_zero_iff.mp he).1
  obtain ⟨F,hF⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨G,hG⟩ := EuclideanDomain.gcd_dvd_right f g
  refine ⟨a,F,G,ha,?_,hF,hG⟩
  refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
  apply mul_left_cancel₀ ha
  calc
    _ = (a * F) * EuclideanDomain.gcdA f g + (a * G) * EuclideanDomain.gcdB f g := by ring
    _ = a * 1 := by rw [show a * F = f from hF.symm, show a * G = g from hG.symm,
      ← EuclideanDomain.gcd_eq_gcd_ab, mul_one]

namespace Two
variable {d k ℓ : ℕ}

theorem rank_one {x y z w : RPoly} (hx : x ≠ 0) (h : x*w = y*z) :
    ∃ b c F G : RPoly, IsCoprime F G ∧ x = b * F ∧ y = b * G ∧
      z = c * F ∧ w = c * G := by
  obtain ⟨b,F,G,hb,hcp,rfl,rfl⟩ := coprime_factor (g := y) hx
  rw [mul_assoc, mul_assoc b G] at h
  have he := mul_left_cancel₀ hb h
  obtain ⟨c,rfl⟩ := hcp.dvd_of_dvd_mul_left (show F ∣ G*z from ⟨w,he.symm⟩)
  refine ⟨b,c,F,G,hcp,rfl,rfl,mul_comm _ _,?_⟩
  apply mul_left_cancel₀ (right_ne_zero_of_mul hx)
  rw [he]
  ring

theorem factor_parts (h : Independent f g)
    (he : evenPart f * oddPart g = evenPart g * oddPart f) :
    ∃ a F G : RPoly, a ≠ 0 ∧ IsCoprime F G ∧ Independent F G ∧
      f = a * sqSub F ∧ g = a * sqSub G := by
  have hr : ∃ b c F G : RPoly, IsCoprime F G ∧
      evenPart f = b*F ∧ evenPart g = b*G ∧ oddPart f = c*F ∧ oddPart g = c*G := by
    by_cases hf : evenPart f = 0
    · have ho : oddPart f ≠ 0 := fun e => h.left ((parts_eq _).trans (by simp [hf,e]))
      obtain ⟨c,b,F,G,hcp,ho₁,ho₂,he₁,he₂⟩ := rank_one (w := evenPart g)
        (y := oddPart g) (z := evenPart f) ho (by rw [mul_comm, ← he, mul_comm])
      exact ⟨b,c,F,G,hcp,he₁,he₂,ho₁,ho₂⟩
    · exact rank_one hf he
  obtain ⟨b,c,F,G,hcp,he₁,he₂,ho₁,ho₂⟩ := hr
  let a := sqSub b + X * sqSub c
  have hf : f = a * sqSub F :=
    (parts_eq f).trans (by rw [he₁,ho₁,sqSub_mul,sqSub_mul]; unfold a; ring)
  have hg : g = a * sqSub G :=
    (parts_eq g).trans (by rw [he₂,ho₂,sqSub_mul,sqSub_mul]; unfold a; ring)
  refine ⟨a,F,G,fun e => h.left (by rw [hf,e,zero_mul]),hcp,?_,hf,hg⟩
  intro x y hl
  apply h x y
  rw [hf,hg]
  calc
    _ = a * sqSub (C x * F + C y * G) := by simp only [sqSub_add,sqSub_mul,sqSub_C]; ring
    _ = 0 := by rw [hl,sqSub_zero,mul_zero]

theorem descend_identity {h : Fin ℓ → RPoly} {M : RPoly → RPoly}
    (hh : h ≠ 0) (he : alternating (perturb 0 M) h f g = 0) :
    evenPart f * oddPart g = evenPart g * oddPart f := by
  rw [(evenFactorization ℓ h f g M).2.1] at he
  exact sub_eq_zero.mp (sqSub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (evenFactor_ne hh)))

theorem descend_zero {h : Fin ℓ → RPoly} {M : RPoly → RPoly}
    (hd : Data d k h f g) (he : alternating (perturb 0 M) h f g = 0) :
    f * negArg g = g * negArg f ∧
    ∃ (a F G : RPoly) (B D : Fin ℓ → RPoly),
      let s := max F.natDegree G.natDegree
      a ≠ 0 ∧ IsCoprime F G ∧ Independent F G ∧ 1 ≤ s ∧ s ≤ d/2 ∧
      f = a * sqSub F ∧ g = a * sqSub G ∧ (B ≠ 0 ∨ D ≠ 0) ∧
      (∀ i, (h i * a).natDegree ≤ d-2*s ∧ h i * a = sqSub (B i) + X * sqSub (D i) ∧
        (B i).natDegree ≤ d/2-s ∧ (D i).natDegree ≤ d/2-s) ∧
      oddPart (alternating (perturb 1 M) h f g) =
        alternating M B F G + alternating M D F G := by
  obtain ⟨_,hk,hf,hg,hi,hh,hb⟩ := hd
  obtain ⟨a,F,G,ha,hcp,hfg,hF,hG⟩ := factor_parts hi (descend_identity hh he)
  rw [hF] at hf
  rw [hG] at hg
  rw [natDegree_mul ha (mt sqSub_eq_zero.mp hfg.left),sqSub_degree] at hf
  rw [natDegree_mul ha (mt sqSub_eq_zero.mp hfg.right),sqSub_degree] at hg
  refine ⟨by rw [hF,hG,negArg_mul,negArg_mul,negArg_sqSub,negArg_sqSub]; ring,
    a,F,G,fun i => evenPart (h i * a),fun i => oddPart (h i * a),ha,hcp,hfg,
    hfg.pos,by omega,hF,hG,?_,?_,?_⟩
  · by_contra! hz
    apply hh
    funext i
    apply (mul_eq_zero.mp (show h i * a = 0 from ?_)).resolve_right ha
    have hb' : evenPart (h i * a) = 0 := congrFun hz.1 i
    have hd' : oddPart (h i * a) = 0 := congrFun hz.2 i
    rw [parts_eq (h i * a),hb',hd']
    simp
  · intro i
    dsimp only
    have ht := hb i
    have hu := natDegree_mul_le (p := h i) (q := a)
    have hev := evenPart_degree (h i * a)
    have hod := oddPart_degree (h i * a)
    exact ⟨by omega,parts_eq _,by omega,by omega⟩
  · rw [hF,hG,odd_alternating]

end Two
end CriticalFeedback
