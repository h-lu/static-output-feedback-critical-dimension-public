module

public import Solution.FiniteScalar

/-! # Denominators in the two finite pole lists -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a J' : ℕ} {D : Nodes J'} {p q : RPoly} {f g : RF} {lam x : ℝ}

@[expose] def HasDen (p : RPoly) (f : RF) : Prop := ∃ r : RPoly, embed p * f = embed r

namespace HasDen

theorem of_grade {k : ℤ} (h : RGrade k (embed p * f)) : HasDen p f := by
  obtain ⟨r,_,hr⟩ := h
  exact ⟨r,hr.symm⟩

theorem poly (p q : RPoly) : HasDen p (embed q) := ⟨p*q,(map_mul ..).symm⟩

theorem add (hf : HasDen p f) (hg : HasDen p g) : HasDen p (f+g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v,by rw [mul_add,hu,hv,map_add]⟩

theorem mul (hf : HasDen p f) (hg : HasDen q g) : HasDen (p*q) (f*g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u*v,by rw [map_mul,mul_mul_mul_comm,hu,hv,map_mul]⟩

theorem left (hf : HasDen p f) (q : RPoly) : HasDen p (embed q*f) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨q*u,by rw [mul_left_comm,hu,map_mul]⟩

theorem atPoint (hf : HasDen p f) (hx : p.eval x ≠ 0) : Val x f (value f x) := by
  obtain ⟨u,hu⟩ := hf
  have ht : Val x f (u.eval x / p.eval x) :=
    ⟨u,p,hx,by rw [← hu,mul_div_cancel_left₀ _ (embed_ne_zero.mpr (Val.denom hx))],rfl⟩
  exact Val.of_regular ht.regular

theorem both (hl : lam ≠ 0) (hf : HasDen (nodeProduct D) f) (hg : HasDen (nodeProduct D) g) :
    HasDen (bothProduct D lam) (f * stretch lam g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  have hs := congrArg (stretchHom hl) hv
  rw [map_mul,stretch_embed hl v] at hs
  refine ⟨C (lam^J')⁻¹ * u * dilate lam v,?_⟩
  rw [map_mul,map_mul,← scalar_eq,show scalar ((lam^J')⁻¹) = (scalar (lam^J'))⁻¹ from map_inv₀ (algebraMap ℝ RF) _,stretch_eq hl]
  apply mul_left_cancel₀ (scalar_ne.mpr (pow_ne_zero J' hl))
  rw [← mul_assoc (scalar _),← both_stretch D hl,mul_mul_mul_comm,hu,
    ← mul_assoc (scalar _) _ (embed (dilate lam v)),← mul_assoc (scalar _),
    mul_inv_cancel₀ (scalar_ne.mpr (pow_ne_zero J' hl)),one_mul]
  exact congrArg (embed u * ·) hs

theorem remove (hd : Valid a D) (hl : lam < 0) (hf : HasDen (bothProduct D lam) f)
    (h₁ : ∀ i, Res (D.z i) f 0) (h₂ : ∀ i, Res (D.z i/lam) f 0) :
    ∃ v, f = embed v := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨v,_,hv⟩ := remove_both hd hl (show RGrade r.natDegree _ from
    ⟨r,grade_nat.mpr le_rfl,hr.symm⟩) h₁ h₂
  exact ⟨v,hv.symm⟩

end HasDen

theorem r₀_den (D : Nodes J') : HasDen (nodeProduct D) (r₀ D) :=
  HasDen.of_grade (partials_grade _ _)

theorem r₀_res (hd : Valid a D) (i : Fin J') : Res (D.z i) (r₀ D) (D.ξ i * D.z i) :=
  partials_res hd.2.1 (fun j => D.ξ j * D.z j) i

theorem neg_val (hd : Valid a D) (hf : HasDen (nodeProduct D) f) (hx : x < 0) :
    Val x f (value f x) :=
  hf.atPoint (factors_ne (z := D.z) fun i => (hx.trans (hd.pos i)).ne)

theorem r₀_poly (hd : Valid a D) {P : RPoly}
    (hf : ∃ v, f = embed v + partials D.z (fun i => D.ξ i*D.z i*P.eval (D.z i))) :
    ∃ u, embed u = f - r₀ D * embed P := by
  obtain ⟨v,rfl⟩ := hf
  obtain ⟨q,_,hq⟩ := partials_mul hd.2.1 (fun i => D.ξ i * D.z i) P
  exact ⟨v+q,by rw [map_add,hq,add_sub_assoc];rfl⟩

theorem rf_den {u P : RPoly} (hu : embed u = f - r₀ D * embed P) :
    HasDen (nodeProduct D) f := by
  rw [← sub_add_cancel f (r₀ D * embed P),← hu,mul_comm (r₀ D)]
  exact (HasDen.poly _ _).add ((r₀_den D).left _)

end CriticalFeedback.Reflection
