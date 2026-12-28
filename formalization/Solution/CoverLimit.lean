module

public import Solution.LastEntry

/-! # Limits in both coordinates of the quadratic extension -/

public section
noncomputable section
open Matrix Filter
namespace CriticalFeedback

theorem FracLim.eventually_ne {ι : Type} {l : Filter ι} {x : ι → RF} {r : RF}
    (h : FracLim l x r) (hr : r ≠ 0) : ∀ᶠ i in l, x i ≠ 0 := by
  obtain ⟨u,v,a,b,hu,hv,hb,he,rfl⟩ := h
  have ha : a ≠ 0 := fun e => hr (by rw [e,map_zero,zero_div])
  filter_upwards [he,hu.eventually_ne ha,hv.eventually_ne hb] with i hi hu' hv'
  rw [hi]
  exact div_ne_zero (embed_ne_zero.mpr hu') (embed_ne_zero.mpr hv')

namespace Dilation
open Bridge

@[expose] def PairLim (x : ℕ → RF) (z : RF) : Prop :=
  ∃ (a b : ℕ → RF) (c d : RF), FracLim atTop a c ∧ FracLim atTop b d ∧
    (∀ i, x i = pairValue (a i) (b i)) ∧ z = pairValue c d

namespace PairLim
variable {x y : ℕ → RF} {z w : RF}

theorem const (x : RF) : PairLim (fun _ => x) x := by
  obtain ⟨a,b,h⟩ := pair_exists x
  exact ⟨_,_,_,_,FracLim.const _ _,FracLim.const _ _,fun _ => h,h⟩

theorem cover (h : FracLim atTop x z) : PairLim (fun i => coverHom (x i)) (coverHom z) :=
  ⟨_,_,_,_,h,FracLim.const _ 0,fun _ => by simp [pair_eval],by simp [pair_eval]⟩

theorem add (h : PairLim x z) (k : PairLim y w) :
    PairLim (fun i => x i + y i) (z+w) := by
  obtain ⟨a,b,c,d,ha,hb,he,rfl⟩ := h
  obtain ⟨a',b',c',d',ha',hb',he',rfl⟩ := k
  refine ⟨_,_,_,_,ha.add ha',hb.add hb',fun i => ?_,?_⟩
  · simp only [he,he',pair_eval,map_add];ring
  rw [pair_eval,pair_eval,pair_eval,map_add,map_add];ring

theorem sub (h : PairLim x z) (k : PairLim y w) :
    PairLim (fun i => x i - y i) (z-w) := by
  obtain ⟨a,b,c,d,ha,hb,he,rfl⟩ := h
  obtain ⟨a',b',c',d',ha',hb',he',rfl⟩ := k
  refine ⟨_,_,_,_,ha.sub ha',hb.sub hb',fun i => ?_,?_⟩
  · simp only [he,he',pair_eval,map_sub];ring
  rw [pair_eval,pair_eval,pair_eval,map_sub,map_sub];ring

theorem mul (h : PairLim x z) (k : PairLim y w) :
    PairLim (fun i => x i * y i) (z*w) := by
  obtain ⟨a,b,c,d,ha,hb,he,rfl⟩ := h
  obtain ⟨a',b',c',d',ha',hb',he',rfl⟩ := k
  refine ⟨_,_,_,_,(ha.mul ha').add (hb.mul hb'),((ha.mul hb').add (hb.mul ha')).add
    (((FracLim.const atTop t).mul hb).mul hb'),fun i => ?_,pair_product _ _ _ _⟩
  simp only [he,he',pair_product]

theorem sum {α : Type} {s : Finset α} {u : ℕ → α → RF} {v : α → RF}
    (h : ∀ i ∈ s, PairLim (fun j => u j i) (v i)) :
    PairLim (fun j => ∑ i ∈ s, u j i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {α : Type} {s : Finset α} {u : ℕ → α → RF} {v : α → RF}
    (h : ∀ i ∈ s, PairLim (fun j => u j i) (v i)) :
    PairLim (fun j => ∏ i ∈ s, u j i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lift {n : ℕ} {A : ℕ → Mat RF n n} {B : Mat RF n n} (h : MatLim A B) :
    PairLim (fun i => liftedDet (A i)) (liftedDet B) := by
  simp only [det_lift,Matrix.det_apply',liftMat,Matrix.add_apply,Matrix.map_apply]
  exact sum fun _ _ => (const _).mul (prod fun _ _ => (const _).add (cover (h _ _)))

theorem scale_limit (h : PairLim x z) (k : PairLim y w) (hn : z ≠ 0)
    {u : ℕ → RF} (he : ∀ i, coverHom (u i) * x i = y i) :
    ∃ v, FracLim atTop u v := by
  obtain ⟨a,b,c,d,ha,hb,hx,rfl⟩ := h
  obtain ⟨a',b',c',d',ha',hb',hy,rfl⟩ := k
  have hu (i) : u i * a i = a' i ∧ u i * b i = b' i := by
    apply pair_unique
    rw [← hy,← he,hx,pair_eval,pair_eval,map_mul,map_mul]
    ring
  by_cases hc : c = 0
  · have hd : d ≠ 0 := fun e => hn (by simp [pair_eval,hc,e])
    refine ⟨_,(hb'.div hb hd).congr ?_⟩
    filter_upwards [hb.eventually_ne hd] with i hi
    exact (div_eq_iff hi).mpr (hu i).2.symm
  refine ⟨_,(ha'.div ha hc).congr ?_⟩
  filter_upwards [ha.eventually_ne hc] with i hi
  exact (div_eq_iff hi).mpr (hu i).1.symm

end PairLim
end Dilation
end CriticalFeedback
