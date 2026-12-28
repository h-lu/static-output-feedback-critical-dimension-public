module

public import Solution.MomentReconstruction
public import Solution.AlternantPolynomial

/-! # Finitely many profiles for the common divisor and its paired factors -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

structure RootProfile where
  q : ℕ
  m : ℕ
  u : Fin q → ℕ
  v : Fin q → ℕ
  w : Fin q → ℕ
  z : Fin q → ℕ

namespace RootProfile
variable (s : RootProfile)
@[expose] def Dp {R : Type} [CommRing R] (α : Fin s.q → R) := grouped α s.m s.u s.v
@[expose] def Up {R : Type} [CommRing R] (α : Fin s.q → R) := grouped α ((s.m+1)/2) s.w s.z
@[expose] def h := (s.m+1)/2 + ∑ i, (s.w i+s.z i)

@[expose] def covers (a : ℕ) (e : Grades) (M : Moments ℂ a) (α : Fin s.q → ℂ)
    (c D : CPoly) : Prop :=
  let P := piStar a M (Hsharp c D)
  c.Monic ∧ D.Monic ∧ sharpCond a e M c D ∧
    (¬ ∃ β, Paired a e D P β) ∧ pattern D α s.m s.u s.v ∧
    (∀ i, s.w i+s.z i = capacity P α s.u s.v i) ∧ s.Up α ∣ D*D.comp (-X) ∧ s.Up α ∣ P

abbrev Code (e : Grades) := Σ q : Fin (e.gap+1), Fin (e.gap+1) ×
  (Fin q.val → Fin (e.gap+1)) × (Fin q.val → Fin (e.gap+1)) ×
  (Fin q.val → Fin (e.gap+1)) × (Fin q.val → Fin (e.gap+1))

@[expose] def decode (b : Code e) : RootProfile :=
  ⟨b.1.val,b.2.1.val,fun i => (b.2.2.1 i).val,fun i => (b.2.2.2.1 i).val,
    fun i => (b.2.2.2.2.1 i).val,fun i => (b.2.2.2.2.2 i).val⟩

variable {s} {M : Moments ℂ a} {x : Fin s.q → ℂ} {c : CPoly}

theorem covers.bounds (hc : s.covers a e M x c D) : s.q ≤ s.h ∧ s.h ≤ e.gap := by
  obtain ⟨_,hd,hs,_,hp,hw,_⟩ := hc
  have hg := hs.2.2.1
  rw [hp.degree] at hg
  unfold h
  simp only [hw]
  have hb := hp.capacity_bounds hd hs.2.2.2.2.2
  refine ⟨hp.conditional hd hs.2.2.2.2.2,?_⟩
  have hl := sum_le_sum (s := univ) fun i _ => (hb i).2.2
  omega

theorem covers.code (hc : s.covers a e M x c D) : ∃ b : Code e, decode b = s := by
  have hq := hc.bounds.1.trans hc.bounds.2
  obtain ⟨_,hd,hs,_,hp,hw,_⟩ := hc
  have hg := hs.2.2.1
  rw [hp.degree] at hg
  have ht (i : Fin s.q) : s.u i+s.v i ≤ e.gap := by
    have h := single_le_sum (f := fun i => s.u i+s.v i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    omega
  have hb (i : Fin s.q) := (hw i).trans_le
    (((hp.capacity_bounds hd hs.2.2.2.2.2 i).2.2).trans (ht i))
  exact ⟨⟨⟨s.q,by omega⟩,⟨s.m,by omega⟩,fun i => ⟨s.u i,by have := ht i;omega⟩,
    fun i => ⟨s.v i,by have := ht i;omega⟩,fun i => ⟨s.w i,by have := hb i;omega⟩,
    fun i => ⟨s.z i,by have := hb i;omega⟩⟩,rfl⟩

theorem cover_exceptional (hm : M ∈ Exceptional a e) :
    ∃ b : Code e, ∃ (α : Fin (decode b).q → ℂ) (c D : CPoly), (decode b).covers a e M α c D := by
  obtain ⟨c,D,hc,hd,hs,hf⟩ := hm
  obtain ⟨q,m,α,u,v,hp⟩ := root_pattern hd
  obtain ⟨w,z,hw,hu,hv⟩ := hp.maximal hd hs.2.2.2.2.2
  let s : RootProfile := ⟨q,m,u,v,w,z⟩
  have ht : s.covers a e M α c D := ⟨hc,hd,hs,hf,hp,hw,hu,hv⟩
  obtain ⟨b,hb⟩ := ht.code
  refine ⟨b,?_⟩
  rw [hb]
  exact ⟨α,c,D,ht⟩

theorem covers.bad (hc : s.covers a e M x c D) (he : s.h ≤ s.q) (hb : s.u = s.v) :
    s.q = e.ℓ+1 ∧ ∀ hq : s.q = e.ℓ+1, alternant a e (hq ▸ x) = 0 := by
  obtain ⟨_,hd,hs,hn,hp,hw,_⟩ := hc
  unfold h at he
  simp only [hw] at he
  obtain ⟨hq,ht⟩ := hp.extreme (a := a) hd hs.2.2.2.2.2 he hb hs.2.2.1
  exact ⟨hq,fun h => by_contra fun h' => hn (ht h h')⟩

theorem covers.trace (hc : s.covers a e M x c D) : signedSum s.u s.v x = 0 := by
  obtain ⟨_,hd,hs,_,hp,_⟩ := hc
  have hg := hs.2.2.1
  exact hp.trace hd (by rw [hg,Grades.gap];omega) (by rw [hg];exact hs.2.2.2.1)

end RootProfile

end CriticalFeedback.Reflection
