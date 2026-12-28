module

public import Solution.GeneralFunctional

/-! # Passage to monic complex factors and back with the derivative conditions intact -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {F : Type} [Field F] {N : Moments F a} {U V : Polynomial F}

variable {e : Grades}

theorem sharp_map {E : Type} [Field E] (f : F →+* E) (c D : Polynomial F) :
    (Hsharp c D).map f = Hsharp (c.map f) (D.map f) := by
  simp only [Hsharp,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_neg,Polynomial.map_X]

theorem applyMom_map {E : Type} [Field E] (f : F →+* E) (a : ℕ) (N : Moments F a)
    (p : Polynomial F) : applyMom a (f ∘ N) (p.map f) = f (applyMom a N p) := by
  simp only [applyMom,coeff_map,_root_.map_sum,_root_.map_mul,Function.comp_apply]

theorem piStar_map {E : Type} [Field E] (f : F →+* E) (a : ℕ) (N : Moments F a)
    (p : Polynomial F) : (piStar a N p).map f = piStar a (f ∘ N) (p.map f) := by
  ext i
  have h : coeffTail (p.map f) i = (coeffTail p i).map f := by
    ext;rw [coeff_tail,coeff_map,coeff_map,coeff_tail]
  rw [coeff_map,piStar_coeff,piStar_coeff,h,applyMom_map,_root_.map_neg]

theorem sharpCond.map {E : Type} [Field E] (h : sharpCond a e N U V) (f : F →+* E) :
    sharpCond a e (f ∘ N) (U.map f) (V.map f) := by
  obtain ⟨hc,ht,hd,h₀,hm,hp⟩ := h
  refine ⟨Polynomial.map_ne_zero hc,(natDegree_map_eq_of_injective f.injective _).trans ht,
    (natDegree_map_eq_of_injective f.injective _).trans hd,by rw [coeff_map,h₀,map_zero],
    fun i hi => ?_,?_⟩
  · rw [← sharp_map,← show (X^i : Polynomial F).map f = X^i by rw [Polynomial.map_pow,
      Polynomial.map_X],← Polynomial.map_mul,applyMom_map,hm i hi,map_zero]
  rw [← sharp_map,← piStar_map]
  simpa only [Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_neg,Polynomial.map_X] using
    Polynomial.map_dvd f hp

theorem sharp_scale (c D : Polynomial F) (x y : F) :
    Hsharp (C x*c) (C y*D) = C (x*y*y)*Hsharp c D := by
  simp only [Hsharp,mul_comp,C_comp,_root_.map_mul]
  ring

theorem product_scale (p : Polynomial F) (x : F) :
    (C x*p)*(C x*p).comp (-X) = C (x*x)*(p*p.comp (-X)) := by
  rw [mul_comp,C_comp,_root_.map_mul]
  ring

theorem sharpCond.scale {x y : F} (h : sharpCond a e N U V) (hx : x ≠ 0) (hy : y ≠ 0) :
    sharpCond a e N (C x*U) (C y*V) := by
  obtain ⟨hc,ht,hd,h₀,hm,hp⟩ := h
  refine ⟨mul_ne_zero (C_ne_zero.mpr hx) hc,(natDegree_C_mul hx).trans ht,
    (natDegree_C_mul hy).trans hd,by rw [coeff_C_mul,h₀,mul_zero],fun i hi => ?_,?_⟩
  · rw [sharp_scale,mul_left_comm,mom_scale,hm i hi,mul_zero]
  rw [sharp_scale,piStar_C_mul,product_scale]
  exact dvd_trans (mul_dvd_mul_right (show C y ∣ (1 : Polynomial F) from (isUnit_iff_ne_zero.mpr hy).map C |>.dvd) V)
    (by rw [one_mul];exact dvd_mul_of_dvd_right hp _)

theorem Paired.unscale {D P : CPoly} {α : Fin (e.ℓ+1) → ℂ} {x y : ℂ}
    (h : Paired a e (C x*D) (C y*P) α) (hx : x ≠ 0) (hy : y ≠ 0) :
    Paired a e D P α := by
  obtain ⟨hn,hi,hd,hp,ha⟩ := h
  refine ⟨hn,hi,?_,fun i => ?_,ha⟩
  · rw [leadingCoeff_mul,leadingCoeff_C,_root_.map_mul,mul_assoc] at hd
    exact mul_left_cancel₀ (C_ne_zero.mpr hx) hd
  have ht := hp i
  simp only [product_scale,derivative_C_mul,eval_mul,eval_C] at ht
  rw [eval_mul]
  exact ⟨(mul_eq_zero.mp ht.1).resolve_left (mul_ne_zero hy hy),
    right_ne_zero_of_mul ht.2.1,right_ne_zero_of_mul ht.2.2⟩

theorem generic_pairs {M : Moments ℂ a} {c D : CPoly} (hm : M ∉ Exceptional a e)
    (h : sharpCond a e M c D) : ∃ α, Paired a e D (piStar a M (Hsharp c D)) α := by
  have hn : D ≠ 0 := by
    intro h0
    have hd := h.2.2.1
    rw [h0,natDegree_zero,Grades.gap] at hd
    omega
  have hv := leadingCoeff_ne_zero.mpr h.1
  have hw := leadingCoeff_ne_zero.mpr hn
  have he := h.scale (inv_ne_zero hv) (inv_ne_zero hw)
  have ht : ∃ α, Paired a e (C D.leadingCoeff⁻¹*D)
      (piStar a M (Hsharp (C c.leadingCoeff⁻¹*c) (C D.leadingCoeff⁻¹*D))) α := by
    by_contra h'
    exact hm ⟨_,_,by rw [Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hv],
      by rw [Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hw],he,h'⟩
  obtain ⟨α,hα⟩ := ht
  rw [sharp_scale,piStar_C_mul] at hα
  exact ⟨α,hα.unscale (inv_ne_zero hw) (by positivity)⟩

theorem realSharpPairs : RealSharpPairs := by
  intro a e M c D _ hg he hm h
  rw [piStar_map,sharp_map]
  exact generic_pairs (hm e hg he) (h.map Complex.ofRealHom)

end CriticalFeedback.Reflection
