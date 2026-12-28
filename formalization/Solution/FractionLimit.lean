module

public import Solution.CoefficientLimits
public import Solution.Reciprocal

/-! # Passing identities to limits in a rational function field

Numerators and denominators may share arbitrary factors. One presentation
with nonzero limiting denominator suffices. No topology on RF is needed.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback

variable {ι : Type} {l : Filter ι} {u v : ι → RPoly} {a b : RPoly}

theorem CoeffTendsto.eventually_ne (h : CoeffTendsto l u a) (ha : a ≠ 0) :
    ∀ᶠ i in l, u i ≠ 0 := by
  have hn : a.coeff a.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr ha
  filter_upwards [(h _).eventually_ne hn] with i hi
  exact fun e => hi (by rw [e,coeff_zero])

theorem CoeffTendsto.unique [l.NeBot] (h : CoeffTendsto l u a) (k : CoeffTendsto l v b)
    (e : u =ᶠ[l] v) : a = b := by
  ext j
  exact tendsto_nhds_unique ((h j).congr' (e.mono fun _ hi => congrArg (·.coeff j) hi)) (k j)

@[expose] def FracLim (l : Filter ι) (x : ι → RF) (r : RF) : Prop :=
  ∃ (u v : ι → RPoly) (a b : RPoly), CoeffTendsto l u a ∧ CoeffTendsto l v b ∧ b ≠ 0 ∧
    (∀ᶠ i in l, x i = embed (u i) / embed (v i)) ∧ r = embed a / embed b

namespace FracLim

variable {x y : ι → RF} {r s : RF}

theorem const (l : Filter ι) (r : RF) : FracLim l (fun _ => r) r :=
  ⟨_,_,_,_,CoeffTendsto.const l r.num,CoeffTendsto.const l r.denom,r.denom_ne_zero,
    Eventually.of_forall fun _ => (RatFunc.num_div_denom r).symm,(RatFunc.num_div_denom r).symm⟩

theorem polynomial (h : CoeffTendsto l u a) : FracLim l (fun i => embed (u i)) (embed a) :=
  ⟨_,_,_,_,h,CoeffTendsto.const l 1,one_ne_zero,by simp,by simp⟩

theorem real {z : ι → ℝ} {a : ℝ} (h : Tendsto z l (𝓝 a)) :
    FracLim l (fun i => algebraMap ℝ RF (z i)) (algebraMap ℝ RF a) := by
  simpa only [mul_one,embed_C] using polynomial ((CoeffTendsto.const l 1).C_mul h)

theorem congr (h : FracLim l x r) (e : x =ᶠ[l] y) : FracLim l y r := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,hr⟩ := h
  exact ⟨u,v,a,b,hu,hv,hb,e.symm.trans he,hr⟩

theorem unique [l.NeBot] (h : FracLim l x r) (k : FracLim l x s) : r = s := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,rfl⟩ := h
  obtain ⟨w,t,c,d,hw,ht,hd,hf,rfl⟩ := k
  rw [div_eq_div_iff (embed_ne_zero.mpr hb) (embed_ne_zero.mpr hd),← map_mul,← map_mul]
  apply congrArg embed
  apply (hu.mul ht).unique (hw.mul hv)
  filter_upwards [he,hf,hv.eventually_ne hb,ht.eventually_ne hd] with i hi hj hi' hj'
  apply embed_injective
  rw [map_mul,map_mul,← div_eq_div_iff (embed_ne_zero.mpr hi') (embed_ne_zero.mpr hj')]
  exact hi.symm.trans hj

theorem eq [l.NeBot] (h : FracLim l x r) (k : FracLim l y s) (e : x =ᶠ[l] y) : r = s :=
  (h.congr e).unique k

theorem add (h : FracLim l x r) (k : FracLim l y s) :
    FracLim l (fun i => x i + y i) (r+s) := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,rfl⟩ := h
  obtain ⟨w,t,c,d,hw,ht,hd,hf,rfl⟩ := k
  refine ⟨_,_,_,_,(hu.mul ht).add (hv.mul hw),hv.mul ht,mul_ne_zero hb hd,?_,?_⟩
  · filter_upwards [he,hf,hv.eventually_ne hb,ht.eventually_ne hd] with i hi hj hi' hj'
    rw [hi,hj,map_add,map_mul,map_mul,map_mul,
      div_add_div _ _ (embed_ne_zero.mpr hi') (embed_ne_zero.mpr hj')]
  rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (embed_ne_zero.mpr hb) (embed_ne_zero.mpr hd)]

theorem mul (h : FracLim l x r) (k : FracLim l y s) :
    FracLim l (fun i => x i * y i) (r*s) := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,rfl⟩ := h
  obtain ⟨w,t,c,d,hw,ht,hd,hf,rfl⟩ := k
  refine ⟨_,_,_,_,hu.mul hw,hv.mul ht,mul_ne_zero hb hd,?_,?_⟩
  · filter_upwards [he,hf] with i hi hj
    rw [hi,hj,map_mul,map_mul,div_mul_div_comm]
  rw [map_mul,map_mul,div_mul_div_comm]

theorem inv (h : FracLim l x r) (hr : r ≠ 0) : FracLim l (fun i => (x i)⁻¹) r⁻¹ := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,rfl⟩ := h
  refine ⟨_,_,_,_,hv,hu,fun ha => hr (by rw [ha,map_zero,zero_div]),?_,inv_div _ _⟩
  filter_upwards [he] with i hi
  rw [hi,inv_div]

theorem div (h : FracLim l x r) (k : FracLim l y s) (hs : s ≠ 0) :
    FracLim l (fun i => x i / y i) (r/s) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hs)

theorem sum {α : Type} {t : Finset α} {x : ι → α → RF} {r : α → RF}
    (h : ∀ a ∈ t, FracLim l (fun i => x i a) (r a)) :
    FracLim l (fun i => ∑ a ∈ t, x i a) (∑ a ∈ t, r a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const l 0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod {α : Type} {t : Finset α} {x : ι → α → RF} {r : α → RF}
    (h : ∀ a ∈ t, FracLim l (fun i => x i a) (r a)) :
    FracLim l (fun i => ∏ a ∈ t, x i a) (∏ a ∈ t, r a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const l 1
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem det {α : Type} [Fintype α] [DecidableEq α] {Y : ι → Matrix α α RF}
    {A : Matrix α α RF} (h : ∀ i j, FracLim l (fun n => Y n i j) (A i j)) :
    FracLim l (fun n => (Y n).det) A.det := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => (const _ _).mul (prod fun _ _ => h _ _)

theorem map_poly {d : ℕ} (f : RF →+* RF)
    (hf : ∀ a, f (algebraMap ℝ RF a) = algebraMap ℝ RF a) (h : Converges l d u a) :
    FracLim l (fun i => f (embed (u i))) (f (embed a)) := by
  have he (p : RPoly) (hp : p.natDegree ≤ d) :
      f (embed p) = ∑ j ∈ Finset.range (d+1), algebraMap ℝ RF (p.coeff j) * f (Bridge.t^j) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    simp only [map_sum,map_mul,embed_C,map_pow,hf,Bridge.t]
  rw [he _ h.1]
  refine (sum (x := fun i j => algebraMap ℝ RF ((u i).coeff j) * f (Bridge.t^j))
    (fun j _ => (real (h.coeffs j)).mul (const _ _))).congr ?_
  exact h.2.1.mono fun _ hi => (he _ hi).symm

theorem real_closed [l.NeBot] (h : FracLim l x r)
    (he : ∀ᶠ i in l, ∃ c, x i = algebraMap ℝ RF c) :
    ∃ c, r = algebraMap ℝ RF c := by
  obtain ⟨u,v,a,b,hu,hv,hb,hf,rfl⟩ := h
  let j := b.natDegree
  have hn : b.coeff j ≠ 0 := leadingCoeff_ne_zero.mpr hb
  let z := fun i => (u i).coeff j / (v i).coeff j
  have hz : Tendsto z l (𝓝 (a.coeff j / b.coeff j)) := (hu j).div (hv j) hn
  refine ⟨_,(polynomial hu |>.div (polynomial hv) (embed_ne_zero.mpr hb)).eq (real hz) ?_⟩
  filter_upwards [he,hf,(hv j).eventually_ne hn,hv.eventually_ne hb] with i hi hi' hn' hv'
  obtain ⟨c,hc⟩ := hi
  have ht := hi'.symm.trans hc
  have hs : u i = C c * v i := embed_injective (by
    rw [map_mul,embed_C]; exact (div_eq_iff (embed_ne_zero.mpr hv')).mp ht)
  rw [ht,show z i = c by simp [z,hs,mul_div_cancel_right₀ _ hn']]

theorem line [l.NeBot] (h : FracLim l x r) (hs : s ≠ 0)
    (he : ∀ᶠ i in l, ∃ c, x i = algebraMap ℝ RF c * s) :
    ∃ c, r = algebraMap ℝ RF c * s := by
  obtain ⟨c,hc⟩ := (h.div (const l s) hs).real_closed (he.mono fun _ hi =>
    hi.imp fun _ e => (div_eq_iff hs).mpr e)
  exact ⟨c,(div_eq_iff hs).mp hc⟩

end FracLim

end CriticalFeedback
