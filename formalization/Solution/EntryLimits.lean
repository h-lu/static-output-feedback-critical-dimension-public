module

public import Solution.CoverLimit

/-! # Polynomial numerators in the normalized graph and their twisted limits -/

public section
noncomputable section
open Matrix Polynomial Filter
namespace CriticalFeedback.Dilation

variable {s n k : ℕ} {d : Size} {l : Block}

theorem minorGrade.entry {q c : ℝ} {G : Graph} (h : minorGrade d l q c G)
    (i j : Fin l.r) :
    RGrade (gradeBound d ((l.i:ℤ)+1-d.a) (i.val+(j.val:ℤ)))
      (embed G.w * anti l.r G.b q c i.val j.val) := by
  have he := h.unsorted (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  simpa [det_fin_one,hankel] using he

theorem minorGrade.numerator {q c : ℝ} {G : Graph} (h : minorGrade d l q c G)
    (hq : q ≠ 0) (hk : k < l.r) :
    RGrade (gradeBound d ((l.i:ℤ)+1-d.a) k) (embed G.w * G.b k) := by
  have he := h.entry ⟨0,by omega⟩ ⟨k,hk⟩
  simpa [anti,hk,twist_zero hq] using he

theorem omegaRep.first_row {q c : ℝ} {G : Graph} {V : Blade (s+s) s}
    (h : omegaRep s q c G V) (hq : q ≠ 0) (hs : 1 ≤ s) (j : Fin s) :
    embed (V (Function.update (Fin.castAdd s) j (Fin.natAdd s ⟨0,hs⟩))) =
      embed G.w * G.b (j.val+1) := by
  have ht : (omegaGraph s q c G).submatrix (Fin.castAdd s) id = 1 := upper_stack _ _
  rw [h _,det_replace_pivot ht,omegaGraph,stack_bottom,short_apply]
  simp [anti,sg,sign,twist_zero hq]

@[expose] def EntryLimit (L : ℕ) (G : ℕ → Graph) (k : ℕ) (p : RPoly) :=
  ∃ u : ℕ → RPoly, (∀ i, embed (u i) = embed (G i).w * (G i).b k) ∧ PolyLimit L u p

@[expose] def quotGraph (w : RPoly) (p : ℕ → RPoly) : Graph :=
  ⟨w,fun k => embed (p k) / embed w,0⟩

variable {q c : ℕ → ℝ} {G : ℕ → Graph} {Ω : ℕ → Blade (s+s) s}
  {Z : Blade (s+s) s} {w : RPoly} {p : ℕ → RPoly}

theorem normalizedGraphs.tail_limits (h : normalizedGraphs d l s q c G Ω Z) (hs : 1 ≤ s) :
    ∃ p : ℕ → RPoly, ∀ k < s+1, EntryLimit (d.L+s) (noFirst ∘ G) k (p k) := by
  have he (k : ℕ) : ∃ p, k < s+1 → EntryLimit (d.L+s) (noFirst ∘ G) k p := by
    by_cases hk : k < s+1
    · cases k with
      | zero =>
        exact ⟨0,fun _ => ⟨fun _ => 0,fun i => by simp [noFirst],
          by simp [PolyLimit,Converges]⟩⟩
      | succ k =>
        let r := Function.update (Fin.castAdd s) (⟨k,by omega⟩ : Fin s) (Fin.natAdd s ⟨0,hs⟩)
        refine ⟨Z r,fun _ => ⟨_,fun i => ?_,h.2.2 r⟩⟩
        exact omegaRep.first_row (h.2.1 i).2.1 (h.1.1 i).1.ne hs ⟨k,by omega⟩
    exact ⟨0,fun h' => (hk h').elim⟩
  choose p hp using he
  exact ⟨p,hp⟩

theorem EntryLimit.twists {L K : ℕ} {z : RPoly} (h : EntryLimit L G k z)
    (hq : approach q c) (hw : PolyLimit K (fun i => (G i).w) w)
    (hn : w ≠ 0) (hu : ∀ i, (G i).w ≠ 0) (j : ℕ) :
    FracLim atTop (fun i => twist (q i) (c i) j ((G i).b k))
      (twist (-1) 0 j (embed z / embed w)) := by
  obtain ⟨u,he,ht⟩ := h
  have hv := hq.twist hw j
  have ha : twist (-1) 0 j (embed w) ≠ 0 := by
    rw [twist_eq (by norm_num : (-1:ℝ) ≠ 0)]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (embed_ne_zero.mpr hn)
  have hb : twist (-1) 0 j (embed z / embed w) =
      twist (-1) 0 j (embed z) / twist (-1) 0 j (embed w) := by
    rw [twist_eq (by norm_num : (-1:ℝ) ≠ 0),map_div₀]
  rw [hb]
  apply ((hq.twist ht j).div hv ha).congr
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [he,twist_eq (hq.1 i).1.ne,← map_div₀,mul_div_cancel_left₀ _ (embed_ne_zero.mpr (hu i))]

theorem bigH_limit {L K : ℕ} (hq : approach q c) (hw : PolyLimit K (fun i => (G i).w) w)
    (hn : w ≠ 0) (hu : ∀ i, (G i).w ≠ 0) (hp : ∀ k < n, EntryLimit L G k (p k)) :
    MatLim (fun i => bigH n (q i) (c i) (G i)) (bigH n (-1) 0 (quotGraph w p)) := by
  intro a b
  simp only [H_apply,anti]
  split_ifs with h <;> first | exact FracLim.const _ _ |
    exact ((FracLim.const _ _).mul ((hp _ h).twists hq hw hn hu _)).add (FracLim.const _ _)

end CriticalFeedback.Dilation
