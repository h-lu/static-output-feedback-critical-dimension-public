module

public import Solution.PoleCancellation

/-! # Descending pole removal by adjacent two-by-two minors -/

public section
noncomputable section
open Polynomial Matrix
namespace CriticalFeedback.Dilation

variable {d : Size} {l : Block} {q c : ℝ} {G : Graph} {j : ℕ}

theorem shifted_numerator (h : minorGrade d l q c G) (hj : 1 ≤ j) (hk : j < l.r) :
    ∃ g, embed g = embed G.w * twist q c 1 (G.b j) := by
  obtain ⟨g,_,he⟩ := h.entry ⟨1,by omega⟩ ⟨j-1,by omega⟩
  refine ⟨g,?_⟩
  simpa only [anti,show 1+(j-1)=j by omega,ite_eq_left hk] using he

theorem pole_minor (h : minorGrade d l q c G) (hq : q ≠ 0)
    (hj : 1 ≤ j) (hk : j < l.r) (ha : j+1 < l.r → G.b (j+1) = 0) :
    ∃ p, embed p = embed G.w * (G.b j * twist q c 1 (G.b j)) := by
  let I : Fin 2 → Fin l.r := ![⟨0,by omega⟩,⟨1,by omega⟩]
  let J : Fin 2 → Fin l.r := ![⟨j-1,by omega⟩,⟨j,hk⟩]
  obtain ⟨p,_,he⟩ := h.unsorted I J
  have ht : anti l.r G.b q c 1 j = 0 := by
    rw [anti,Nat.add_comm 1 j]
    split_ifs with hn
    · rw [ha hn,twist_eq hq,map_zero]
    rfl
  refine ⟨-p,?_⟩
  rw [map_neg,he,Matrix.det_fin_two]
  change -(embed G.w * (anti l.r G.b q c 0 (j-1) * anti l.r G.b q c 1 j -
    anti l.r G.b q c 0 j * anti l.r G.b q c 1 (j-1))) = _
  rw [ht,mul_zero,zero_sub,mul_neg,neg_neg,anti,anti,zero_add,ite_eq_left hk,twist_zero hq,
    show 1+(j-1)=j by omega,ite_eq_left hk]

theorem pole_step (hd : d.valid) (hi : l.i = d.a) (hq : q ≠ 0)
    (h : minorGrade d l q c G) (hw : G.w.natDegree = d.L) (hs : simpleSeparated q c G.w)
    (hj : 1 ≤ j) (hk : j < l.r) (ha : j+1 < l.r → G.b (j+1) = 0) : G.b j = 0 := by
  obtain ⟨f,hf,he⟩ := h.numerator hq hk
  obtain ⟨g,hg⟩ := shifted_numerator h hj hk
  obtain ⟨p,hp⟩ := pole_minor h hq hj hk ha
  have hb : f.natDegree < G.w.natDegree := by
    rw [hw]
    rcases hf with rfl|hf
    · rw [natDegree_zero];exact Nat.zero_lt_of_lt hd.a_lt_L
    rw [hi,show (d.a:ℤ)+1-d.a = 1 by ring,gradeBound] at hf
    have := hd.2.2.1
    simp only [one_pow,mul_one] at hf
    omega
  have hz : f = 0 := by
    apply hs.cancel (g := g) hq hb
    · apply embed_injective
      rw [map_mul,map_mul,← twist_embed hq,← twist_embed hq,hg,he,twist_eq hq,map_mul]
      ring
    refine ⟨p,embed_injective ?_⟩
    rw [map_mul,map_mul,he,hg,hp]
    ring
  rw [hz,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (embed_ne_zero.mpr (fun e => hs.1.ne_zero (by rw [e,Polynomial.map_zero])))

theorem removePoles : RemovePoles := by
  intro d l hd _ _ hi q c G hq h hw hs i hi' hir
  have he (j : ℕ) (hle : j ≤ l.r) : 1 ≤ j → j < l.r → G.b j = 0 := by
    refine Nat.decreasingInduction (motive := fun k _ => 1 ≤ k → k < l.r → G.b k = 0)
      (fun j _ ih hj hk => pole_step hd hi hq.1.ne h hw hs hj hk (ih (by omega)))
      (fun _ hj => (lt_irrefl _ hj).elim) hle
  exact he i hir.le hi' hir

end CriticalFeedback.Dilation
