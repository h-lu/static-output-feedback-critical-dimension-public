module

public import Solution.NodeSystem

/-! # Simple poles, regular values and removal of a prescribed denominator -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {J : ℕ} {z c : Fin J → ℝ} {x y w : ℝ} {f g : RF} {k : ℤ}

@[expose] def Res (x : ℝ) (f : RF) (y : ℝ) := Val x ((tRF - scalar x)*f) y

namespace Res

theorem of_val (h : Val x f y) : Res x f 0 := by
  simpa only [Res,sub_self,zero_mul] using ((Val.var x).sub (Val.real x x)).mul h

theorem actual (h : Res x f y) : value ((tRF-scalar x)*f) x = y := Val.actual h

theorem unique (h : Res x f y) (g : Res x f w) : y = w := h.actual.symm.trans g.actual

theorem add (h : Res x f y) (r : Res x g w) : Res x (f+g) (y+w) := by
  rw [Res,mul_add]
  exact Val.add h r

theorem sub (h : Res x f y) (r : Res x g w) : Res x (f-g) (y-w) := by
  rw [Res,mul_sub]
  exact Val.sub h r

theorem mul (h : Res x f y) (r : Val x g w) : Res x (f*g) (y*w) := by
  rw [Res,← mul_assoc]
  exact Val.mul h r

theorem left (h : Res x f y) (r : Val x g w) : Res x (g*f) (w*y) := by
  rw [mul_comm,mul_comm w]
  exact h.mul r

theorem div (h : Res x f y) (r : Val x g w) (hw : w ≠ 0) : Res x (f/g) (y/w) := by
  rw [Res,← mul_div_assoc]
  exact Val.div h r hw

theorem simple (x y : ℝ) : Res x (scalar y / (tRF - scalar x)) y := by
  rw [Res,mul_div_cancel₀ _ (t_sub_ne x)]
  exact Val.real _ _

theorem sum {ι : Type} {s : Finset ι} {f : ι → RF} {v : ι → ℝ}
    (h : ∀ i ∈ s, Res x (f i) (v i)) : Res x (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  rw [Res,mul_sum]
  exact Val.sum h

theorem stretch_at {lam : ℝ} (h : Res (lam*x) f y) (hl : lam ≠ 0) :
    Res x (stretch lam f) (y/lam) := by
  have ht := (Val.stretch_at h).div (Val.real x lam) hl
  rw [stretch_eq hl,map_mul,map_sub,stretch_var,stretch_scalar,
    show scalar (lam*x) = scalar lam * scalar x from map_mul (algebraMap ℝ RF) _ _,
    ← mul_sub, mul_assoc,mul_div_cancel_left₀ _ (scalar_ne.mpr hl)] at ht
  rwa [Res,stretch_eq hl]

end Res

theorem partials_val (h : ∀ i, x ≠ z i) (c : Fin J → ℝ) :
    Val x (partials z c) (∑ i, c i / (x-z i)) :=
  Val.sum fun i _ => Val.simple _ (h i)

theorem partials_res (hz : Function.Injective z) (c : Fin J → ℝ) (i : Fin J) :
    Res (z i) (partials z c) (c i) := by
  rw [partials,← add_sum_erase _ _ (mem_univ i)]
  have ht : Val (z i) (∑ j ∈ univ.erase i, scalar (c j) / (tRF - scalar (z j)))
      (∑ j ∈ univ.erase i, c j / (z i - z j)) :=
    Val.sum fun j hj => Val.simple _ (hz.ne (mem_erase.mp hj).1.symm)
  simpa only [add_zero] using (Res.simple (z i) (c i)).add (Res.of_val ht)

@[expose] def factors (z : Fin J → ℝ) : RPoly := ∏ i, (X-C (z i))
@[expose] def omitFactor (z : Fin J → ℝ) (i : Fin J) : RPoly :=
  ∏ j ∈ univ.erase i, (X-C (z j))

theorem factors_monic (z : Fin J → ℝ) : (factors z).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem factors_degree (z : Fin J → ℝ) : (factors z).natDegree = J := by
  rw [factors,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem factors_grade (z : Fin J → ℝ) : RGrade J (embed (factors z)) :=
  ⟨_,grade_nat.mpr (factors_degree z).le,rfl⟩

theorem omit_mul (z : Fin J → ℝ) (i : Fin J) : omitFactor z i * (X-C (z i)) = factors z :=
  prod_erase_mul _ (fun j => X-C (z j)) (mem_univ i)

theorem factors_eval (z : Fin J → ℝ) (i : Fin J) : (factors z).eval (z i) = 0 := by
  rw [← omit_mul z i];simp

theorem factors_ne (h : ∀ i, x ≠ z i) : (factors z).eval x ≠ 0 := by
  rw [factors,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by rw [eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr (h i)

theorem factors_dvd (hz : Function.Injective z) {p : RPoly} (he : ∀ i, p.eval (z i) = 0) :
    factors z ∣ p :=
  Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hz) fun i => dvd_iff_isRoot.mpr (he i)

theorem partials_grade (z c : Fin J → ℝ) :
    RGrade ((J:ℤ)-1) (embed (factors z) * partials z c) := by
  rw [partials,mul_sum]
  apply RGrade.sum
  intro i _
  have hd : grade ((J:ℤ)-1) (omitFactor z i) := by
    right
    rw [omitFactor,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [card_erase_of_mem (mem_univ i)]
    have := i.isLt
    omega
  refine ⟨_,hd.scale (c i),?_⟩
  rw [← omit_mul z i,map_mul,map_mul,map_sub,embed_C,embed_C,tRF,scalar,scalar]
  have := t_sub_ne (z i)
  unfold tRF scalar at this
  field_simp

theorem remove_factors (hz : Function.Injective z) (hf : RGrade k (embed (factors z)*f))
    (hr : ∀ i, Res (z i) f 0) : RGrade (k-J) f := by
  obtain ⟨p,hp,he⟩ := hf
  have ha (i : Fin J) : p.eval (z i) = 0 := by
    have ht := (Val.poly (z i) (omitFactor z i)).mul (hr i)
    rw [mul_zero] at ht
    apply (Val.poly _ _).eq ht
    rw [he,← omit_mul z i,map_mul,map_sub,tRF,scalar_eq,mul_assoc]
  obtain ⟨q,hq⟩ := factors_dvd hz ha
  rw [hq,map_mul] at he
  rw [hq] at hp
  refine ⟨q,?_,mul_left_cancel₀ (embed_ne_zero.mpr (factors_monic z).ne_zero) he⟩
  by_cases hn : q = 0
  · exact .inl hn
  have ht := hp.resolve_left (mul_ne_zero (factors_monic z).ne_zero hn)
  rw [natDegree_mul (factors_monic z).ne_zero hn,factors_degree] at ht
  exact .inr (by omega)

theorem partials_decomp (hz : Function.Injective z) {b : ℕ} (hf : clears (factors z) (J+b) f)
    (hr : ∀ i, Res (z i) f (c i)) :
    ∃ p : RPoly, p.natDegree ≤ b ∧ f = embed p + partials z c := by
  obtain ⟨p,he,hp⟩ := hf
  have hg : RGrade (↑(J+b:ℕ)) (embed (factors z) * (f - partials z c)) := by
    rw [mul_sub,he]
    exact RGrade.sub ⟨p,grade_nat.mpr hp,rfl⟩ ((partials_grade _ _).mono (by omega))
  have ht := remove_factors hz hg fun i => by
    simpa only [sub_self] using (hr i).sub (partials_res hz c i)
  obtain ⟨q,hq,h⟩ := RGrade.iff.mp (ht.mono (show (↑(J+b:ℕ):ℤ)-J ≤ b by omega))
  exact ⟨q,hq,by rw [h,sub_add_cancel]⟩

end CriticalFeedback.Reflection
