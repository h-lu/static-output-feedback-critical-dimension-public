module

public import Solution.DisplacementBound
public import Support.Scalar

/-! # Regular evaluation at real arguments for rational functions -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {x y z lam : ℝ} {f g : RF}

theorem scalar_eq (c : ℝ) : scalar c = embed (C c) := (embed_C _).symm
theorem scalar_ne : scalar x ≠ 0 ↔ x ≠ 0 := by rw [scalar_eq,embed_ne_zero,C_ne_zero]
theorem tRF_ne : tRF ≠ 0 := embed_ne_zero.mpr X_ne_zero
theorem t_sub_ne (z : ℝ) : tRF - scalar z ≠ 0 := by
  rw [tRF,scalar_eq,← map_sub,embed_ne_zero]
  exact (monic_X_sub_C z).ne_zero

@[expose] def Val (x : ℝ) (f : RF) (y : ℝ) : Prop :=
  ∃ p q : RPoly, q.eval x ≠ 0 ∧ f = embed p / embed q ∧ y = p.eval x / q.eval x

namespace Val

theorem denom {p : RPoly} (h : p.eval x ≠ 0) : p ≠ 0 := fun e => h (by rw [e,eval_zero])

theorem regular (h : Val x f y) : f.denom.eval x ≠ 0 := by
  obtain ⟨p,q,hq,he,_⟩ := h
  obtain ⟨r,hr⟩ := (RatFunc.denom_dvd (x := f) (denom hq)).mpr ⟨p,he⟩
  exact fun hz => hq (by rw [hr,eval_mul,hz,zero_mul])

theorem actual (h : Val x f y) : value f x = y := by
  have hd := h.regular
  obtain ⟨p,q,hq,he,rfl⟩ := h
  have ht := (RatFunc.num_mul_eq_mul_denom_iff (x := f) (p := p) (denom hq)).mpr he
  change f.num.eval x / f.denom.eval x = _
  rw [div_eq_div_iff hd hq,← eval_mul,← eval_mul,ht]

theorem of_regular (h : f.denom.eval x ≠ 0) : Val x f (value f x) :=
  ⟨_,_,h,(RatFunc.num_div_denom _).symm,rfl⟩

theorem unique (h : Val x f y) (g : Val x f z) : y = z := h.actual.symm.trans g.actual

theorem eq (h : Val x f y) (k : Val x g z) (he : f = g) : y = z := h.unique (he.symm ▸ k)

theorem poly (x : ℝ) (p : RPoly) : Val x (embed p) (p.eval x) :=
  ⟨p,1,by simp,by simp,by simp⟩
theorem real (x y : ℝ) : Val x (scalar y) y := by simpa only [scalar_eq,eval_C] using poly x (C y)
theorem var (x : ℝ) : Val x tRF x := by simpa only [tRF,eval_X] using poly x X
theorem zero (x : ℝ) : Val x 0 0 := by simpa using poly x 0
theorem one (x : ℝ) : Val x 1 1 := by simpa using poly x 1

theorem add (h : Val x f y) (k : Val x g z) : Val x (f+g) (y+z) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,rfl,rfl⟩ := k
  exact ⟨p*s+q*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _
      (embed_ne_zero.mpr (denom hq)) (embed_ne_zero.mpr (denom hs))],
    by rw [eval_add,eval_mul,eval_mul,eval_mul,div_add_div _ _ hq hs]⟩

theorem mul (h : Val x f y) (k : Val x g z) : Val x (f*g) (y*z) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,rfl,rfl⟩ := k
  exact ⟨p*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,
    by rw [map_mul,map_mul,div_mul_div_comm],by rw [eval_mul,eval_mul,div_mul_div_comm]⟩

theorem neg (h : Val x f y) : Val x (-f) (-y) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  exact ⟨-p,q,hq,by rw [map_neg,neg_div],by rw [eval_neg,neg_div]⟩

theorem sub (h : Val x f y) (k : Val x g z) : Val x (f-g) (y-z) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

theorem inv (h : Val x f y) (hy : y ≠ 0) : Val x f⁻¹ y⁻¹ := by
  obtain ⟨p,q,_,rfl,rfl⟩ := h
  exact ⟨q,p,left_ne_zero_of_mul (by rw [← div_eq_mul_inv];exact hy),inv_div _ _,inv_div _ _⟩

theorem div (h : Val x f y) (k : Val x g z) (hz : z ≠ 0) : Val x (f/g) (y/z) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hz)

theorem simple (y : ℝ) (h : x ≠ z) :
    Val x (scalar y / (tRF - scalar z)) (y / (x-z)) :=
  (real x y).div ((var x).sub (real x z)) (sub_ne_zero.mpr h)

theorem sum {ι : Type} {s : Finset ι} {f : ι → RF} {v : ι → ℝ}
    (h : ∀ i ∈ s, Val x (f i) (v i)) : Val x (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero x
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem stretch_at (h : Val (lam*x) f y) : Val x (stretch lam f) y := by
  refine ⟨dilate lam f.num,dilate lam f.denom,?_,rfl,?_⟩
  · simpa [dilate,eval_comp] using h.regular
  simpa only [dilate,eval_comp,eval_mul,eval_C,eval_X] using
    (show y = f.num.eval (lam*x) / f.denom.eval (lam*x) from h.actual.symm)

end Val

theorem regular_stretch (hl : lam ≠ 0) : Function.Injective (embed.comp (dilHom lam)) :=
  embed_injective.comp (Function.LeftInverse.injective (g := dilHom lam⁻¹) (dilHom_inv hl))

@[expose] def stretchHom (hl : lam ≠ 0) : RF →+* RF :=
  RatFunc.liftRingHom _ (regularSubst _ (regular_stretch hl))

theorem stretch_eq (hl : lam ≠ 0) : stretch lam = stretchHom hl := by
  funext f
  exact (RatFunc.liftRingHom_apply _ (regularSubst _ (regular_stretch hl)) f).symm

@[simp] theorem stretch_embed (hl : lam ≠ 0) (p : RPoly) :
    stretchHom hl (embed p) = embed (dilHom lam p) :=
  RatFunc.liftRingHom_algebraMap _ (regularSubst _ (regular_stretch hl)) _

@[simp] theorem stretch_scalar (hl : lam ≠ 0) (c : ℝ) :
    stretchHom hl (scalar c) = scalar c := by rw [scalar_eq,stretch_embed,dilHom_C]

@[simp] theorem stretch_var (hl : lam ≠ 0) : stretchHom hl tRF = scalar lam * tRF := by
  rw [tRF,stretch_embed,dilHom_X,map_mul,scalar_eq]

end CriticalFeedback.Reflection
