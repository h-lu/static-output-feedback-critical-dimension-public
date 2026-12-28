module

public import Solution.LimitNorm

/-! # Recovery of the missing numerator and uniform bounds on every entry -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback

theorem Converges.coeffNorm {L : ℕ} {u : ℕ → RPoly} {p : RPoly} (h : PolyLimit L u p) :
    Tendsto (fun i => CriticalFeedback.coeffNorm (u i)) atTop (𝓝 (CriticalFeedback.coeffNorm p)) := by
  have ht (f : RPoly) (hf : f.natDegree ≤ L) :
      Real.sqrt (coeffDot L f f) = CriticalFeedback.coeffNorm f := by
    rw [← Dilation.coeffNorm_sq hf,Real.sqrt_sq (show 0 ≤ CriticalFeedback.coeffNorm f from Real.sqrt_nonneg _)]
  rw [← ht p h.1]
  exact (h.coeffs.dot h.coeffs L).sqrt.congr' (h.2.1.mono fun _ hg => ht _ hg)

namespace Dilation
open Bridge
variable {s : ℕ} {d : Size} {l : Block} {G : ℕ → Graph} {q c : ℕ → ℝ}
  {Ω : ℕ → Blade (s+s) s} {Z : Blade (s+s) s} {B w : RPoly}

theorem normalizedGraphs.recover_first (h : normalizedGraphs d l s q c G Ω Z)
    (hd : d.valid) (hl : l.r = s+1) (hs : 1 ≤ s) (hb : strictLimit d s q c G B)
    (hw : PolyLimit d.L (fun i => (G i).w) w) (hn : w ≠ 0) {ξ : ℝ}
    (hx : Tendsto (fun i => (G i).ξ) atTop (𝓝 ξ)) :
    ∃ z, EntryLimit (d.L+s) G 0 z := by
  obtain ⟨p,hp⟩ := h.tail_limits hs
  let H := bigH (s+1) (-1) 0 (quotGraph w p)
  have hv := bigH_limit (G := noFirst ∘ G) h.1 hw hn (fun i => (h.2.1 i).1.2.1) hp
  have ht := cofactor_limit h.1 hb.omit hw hv
  have hz : liftedDet (lowerCorner H) ≠ 0 :=
    corner_lift_ne _ (right_ne_zero_of_mul (right_ne_zero_of_mul
      (ht ▸ (embed_ne_zero.mpr hb.2.1) : embed w * flipHom (embed w) *
        (sg s * (lowerCorner (normMat H)).det) ≠ 0)))
  have ha := ((PairLim.cover (FracLim.real hx)).mul (PairLim.const (t^exponentN d l))).sub
    ((PairLim.cover (FracLim.polynomial hw.coeffs)).mul (PairLim.lift hv))
  obtain ⟨v,hm⟩ := (PairLim.lift hv.corner).scale_limit ha hz
    (u := fun i => embed (G i).w * (G i).b 0) (fun i => by
      have he := lastEntry d l s hd hl hs _ _ _ (h.1.1 i) (h.2.1 i).1
      rw [subst_cover,noFirst_corner] at he
      dsimp only [Function.comp_apply]
      rw [cover_real,cover_embed]
      exact he)
  have hk (i : ℕ) : ∃ z : RPoly, z.natDegree ≤ d.L+s ∧ embed z = embed (G i).w * (G i).b 0 := by
    apply RGrade.iff.mp
    apply ((h.2.1 i).1.2.2.2.1.numerator (h.1.1 i).1.ne (by omega)).mono
    exact (grade_le_L hd (by omega)).trans (by omega)
  choose f hf he using hk
  have hf' : FracLim atTop (fun i => embed (f i)) v :=
    hm.congr (Eventually.of_forall fun i => (he i).symm)
  obtain ⟨z,hz,_⟩ := hf'.recover (Eventually.of_forall hf)
  exact ⟨z,f,he,hz⟩

theorem normalizedGraphs.entries (h : normalizedGraphs d l s q c G Ω Z)
    (hd : d.valid) (hl : l.r = s+1) (hs : 1 ≤ s) (hb : strictLimit d s q c G B)
    (hw : PolyLimit d.L (fun i => (G i).w) w) (hn : w ≠ 0) {ξ : ℝ}
    (hx : Tendsto (fun i => (G i).ξ) atTop (𝓝 ξ)) :
    ∃ p : ℕ → RPoly, ∀ k < s+1, EntryLimit (d.L+s) G k (p k) := by
  obtain ⟨p,hp⟩ := h.tail_limits hs
  obtain ⟨z,hz⟩ := h.recover_first hd hl hs hb hw hn hx
  refine ⟨Function.update p 0 z,fun k hk => ?_⟩
  cases k with
  | zero => rwa [Function.update_self]
  | succ k =>
    rw [Function.update_of_ne (Nat.succ_ne_zero k)]
    exact hp _ hk

theorem entry_bound {L r : ℕ} {p : ℕ → RPoly} (h : ∀ k < r, EntryLimit L G k (p k)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j, ∀ i < r,
      ∃ f : RPoly, embed f = embed (G j).w * (G j).b i ∧ coeffNorm f ≤ C₀ := by
  have hk (i : Fin r) : ∃ b : ℝ, ∀ j, ∃ f : RPoly,
      embed f = embed (G j).w * (G j).b i.val ∧ coeffNorm f ≤ b := by
    obtain ⟨u,he,hu⟩ := h _ i.isLt
    obtain ⟨b,hb⟩ := (Converges.coeffNorm hu).bddAbove_range
    exact ⟨b,fun j => ⟨_,he j,hb ⟨j,rfl⟩⟩⟩
  choose b hb using hk
  obtain ⟨C,hC⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun j i hi => ?_⟩
  obtain ⟨f,he,hf⟩ := hb ⟨i,hi⟩ j
  exact ⟨f,he,hf.trans ((hC ⟨_,rfl⟩).trans (le_max_right _ _))⟩

end Dilation
end CriticalFeedback
