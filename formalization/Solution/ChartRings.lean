module

public import Solution.FiniteChart

/-! # Combining divisibility at zero and after inverting the variable -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (dilHom dilHom_X)
variable {p q D : RPoly} {f : RF} {lam : ℝ}

/-- A subring containing the polynomials and stable under dilation. -/
structure StableRing where
  ring : Subring RF
  poly : ∀ p, embed p ∈ ring
  moved : ∀ {lam : ℝ} {f}, lam ≠ 0 → f ∈ ring → stretch lam f ∈ ring

theorem StableRing.real (S : StableRing) (x : ℝ) : scalar x ∈ S.ring := by
  rw [scalar_eq];exact S.poly _

@[expose] def atZero : StableRing where
  ring :=
    { carrier := {f | ∃ y, Val 0 f y}
      one_mem' := ⟨1,Val.one _⟩
      zero_mem' := ⟨0,Val.zero _⟩
      mul_mem' := fun ⟨_,hf⟩ ⟨_,hg⟩ => ⟨_,hf.mul hg⟩
      add_mem' := fun ⟨_,hf⟩ ⟨_,hg⟩ => ⟨_,hf.add hg⟩
      neg_mem' := fun ⟨_,hf⟩ => ⟨_,hf.neg⟩ }
  poly p := ⟨_,Val.poly _ p⟩
  moved := by
    rintro lam f _ ⟨y,hy⟩
    exact ⟨y,Val.stretch_at (by rw [mul_zero];exact hy)⟩

theorem HasDen.extend (h : HasDen p f) (q : RPoly) : HasDen (p*q) f := by
  simpa only [map_one,mul_one] using h.mul (HasDen.poly q 1)

theorem HasDen.power_stretch {k : ℕ} (h : HasDen (X^k) f) (hl : lam ≠ 0) :
    HasDen (X^k) (stretch lam f) := by
  obtain ⟨u,hu⟩ := h
  have he := congrArg (stretchHom hl) hu
  rw [map_mul,stretch_embed,stretch_embed,map_pow,dilHom_X,mul_pow,map_mul,← map_pow C,
    ← scalar_eq,mul_assoc] at he
  refine ⟨C ((lam^k)⁻¹) * dilate lam u,?_⟩
  rw [stretch_eq hl,map_mul,← scalar_eq]
  rw [show scalar ((lam^k)⁻¹) = (scalar (lam^k))⁻¹ from map_inv₀ (algebraMap ℝ RF) _]
  apply mul_left_cancel₀ (scalar_ne.mpr (pow_ne_zero k hl))
  rw [he,mul_inv_cancel_left₀ (scalar_ne.mpr (pow_ne_zero k hl))];rfl

@[expose] def awayZero : StableRing where
  ring :=
    { carrier := {f | ∃ k : ℕ, HasDen (X^k) f}
      one_mem' := ⟨0,by simpa only [map_one] using HasDen.poly (X^0) 1⟩
      zero_mem' := ⟨0,by simpa only [map_zero] using HasDen.poly (X^0) 0⟩
      mul_mem' := by
        rintro f g ⟨k,hk⟩ ⟨m,hm⟩
        exact ⟨k+m,by rw [pow_add];exact hk.mul hm⟩
      add_mem' := by
        rintro f g ⟨k,hk⟩ ⟨m,hm⟩
        exact ⟨k+m,by rw [pow_add];exact (hk.extend _).add (by rw [mul_comm];exact hm.extend _)⟩
      neg_mem' := by
        rintro f ⟨k,u,hu⟩
        exact ⟨k,-u,by rw [mul_neg,hu,map_neg]⟩ }
  poly p := ⟨0,HasDen.poly _ p⟩
  moved := fun hl ⟨k,hk⟩ => ⟨k,hk.power_stretch hl⟩

theorem HasDen.dvd_mul (h : HasDen p f) (he : embed q = embed D * f) : D ∣ p * q := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,embed_injective (by rw [map_mul,he,mul_left_comm,hr,map_mul])⟩

theorem both_charts_dvd (h₁ : ∃ f ∈ atZero.ring, embed q = embed D * f)
    (h₂ : ∃ f ∈ awayZero.ring, embed q = embed D * f) : D ∣ q := by
  obtain ⟨f,⟨_,u,p,hp,hf,_⟩,he⟩ := h₁
  obtain ⟨g,⟨n,hn⟩,hg⟩ := h₂
  have hd : HasDen p f := ⟨u,by rw [hf,mul_div_cancel₀ _ (embed_ne_zero.mpr (Val.denom hp))]⟩
  have hc : IsCoprime X p := irreducible_X.coprime_iff_not_dvd.mpr
    (by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact hp)
  obtain ⟨x,y,hxy⟩ := hc.pow_left (m := n)
  rw [← one_mul q,← hxy,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right (hn.dvd_mul hg) x) (dvd_mul_of_dvd_right (hd.dvd_mul he) y)

end CriticalFeedback.Reflection
