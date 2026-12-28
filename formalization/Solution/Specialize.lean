module

public import Solution.PivotEntries

/-! # Specializing rational identities at a regular point -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback

@[expose] def SpecVal (f : RPoly →+* ℂ) (x : RF) (a : ℂ) :=
  ∃ u v : RPoly, f v ≠ 0 ∧ x = embed u / embed v ∧ a = f u / f v

namespace SpecVal
variable {f : RPoly →+* ℂ} {x y : RF} {a b : ℂ}

theorem denom {p : RPoly} (h : f p ≠ 0) : embed p ≠ 0 :=
  embed_ne_zero.mpr (fun e => h (by rw [e,map_zero]))

theorem unique (h : SpecVal f x a) (g : SpecVal f x b) : a = b := by
  obtain ⟨u,v,hv,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,he,rfl⟩ := g
  rw [div_eq_div_iff (denom hv) (denom hs),← map_mul,← map_mul] at he
  rw [div_eq_div_iff hv hs,← map_mul,← map_mul,embed_injective he]

theorem eq (h : SpecVal f x a) (g : SpecVal f y b) (e : x = y) : a = b :=
  h.unique (e.symm ▸ g)

theorem poly (f : RPoly →+* ℂ) (p : RPoly) : SpecVal f (embed p) (f p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem real (f : RPoly →+* ℂ) (r : ℝ) : SpecVal f (algebraMap ℝ RF r) (f (C r)) :=
  embed_C r ▸ poly f (C r)

theorem zero (f : RPoly →+* ℂ) : SpecVal f 0 0 := by simpa using poly f 0
theorem one (f : RPoly →+* ℂ) : SpecVal f 1 1 := by simpa using poly f 1

theorem add (h : SpecVal f x a) (g : SpecVal f y b) : SpecVal f (x+y) (a+b) := by
  obtain ⟨u,v,hv,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,rfl,rfl⟩ := g
  exact ⟨u*s+v*r,v*s,by rw [map_mul];exact mul_ne_zero hv hs,
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (denom hv) (denom hs)],
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hv hs]⟩

theorem mul (h : SpecVal f x a) (g : SpecVal f y b) : SpecVal f (x*y) (a*b) := by
  obtain ⟨u,v,hv,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,rfl,rfl⟩ := g
  exact ⟨u*r,v*s,by rw [map_mul];exact mul_ne_zero hv hs,
    by rw [map_mul,map_mul,div_mul_div_comm],by rw [map_mul,map_mul,div_mul_div_comm]⟩

theorem neg (h : SpecVal f x a) : SpecVal f (-x) (-a) := by
  obtain ⟨u,v,hv,rfl,rfl⟩ := h
  exact ⟨-u,v,hv,by rw [map_neg,neg_div],by rw [map_neg,neg_div]⟩

theorem sub (h : SpecVal f x a) (g : SpecVal f y b) : SpecVal f (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type} {s : Finset ι} {x : ι → RF} {a : ι → ℂ}
    (h : ∀ i ∈ s, SpecVal f (x i) (a i)) : SpecVal f (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero f
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type} {s : Finset ι} {x : ι → RF} {a : ι → ℂ}
    (h : ∀ i ∈ s, SpecVal f (x i) (a i)) : SpecVal f (∏ i ∈ s, x i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one f
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem flip {z : ℝ} (h : SpecVal (Dilation.axisHom z) x a) :
    SpecVal (Dilation.axisHom z) (Dilation.flipHom x) (star a) := by
  obtain ⟨u,v,hv,rfl,rfl⟩ := h
  refine ⟨u.comp (-X),v.comp (-X),?_,?_,?_⟩
  · rw [Dilation.axis_flip]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hv
  · rw [map_div₀,Dilation.flip_embed,Dilation.flip_embed]
  rw [Dilation.axis_flip,Dilation.axis_flip,← map_div₀ (starRingEnd ℂ)]
  rfl

end SpecVal
end CriticalFeedback
