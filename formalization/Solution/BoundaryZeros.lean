module

public import Solution.BoundaryIntegral

/-! # Equality forces the first prefix, a nonzero multiplier and all Gaussian zeros -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

variable {d : Size} {l : Block} {s : ℕ} {q c : ℕ → ℝ} {G : ℕ → Graph}
  {Ω : ℕ → Blade (s+s) s} {Z : Blade (s+s) s}

theorem omegaRep.top {q c : ℝ} {G : Graph} {V : Blade (s+s) s} (h : omegaRep s q c G V) :
    V (Fin.castAdd s) = G.w := by
  apply embed_injective
  have ht : (omegaGraph s q c G).submatrix (Fin.castAdd s) id = 1 := upper_stack _ _
  rw [h _,ht,det_one,mul_one]

theorem normalizedGraphs.pivot (h : normalizedGraphs d l s q c G Ω Z) (hd : d.valid) :
    PolyLimit d.L (fun i => (G i).w) (Z (Fin.castAdd s)) := by
  have he : (fun i => (G i).w) = (fun i => Ω i (Fin.castAdd s)) :=
    funext fun i => (omegaRep.top (h.2.1 i).2.1).symm
  have ht : CoeffTendsto atTop (fun i => (G i).w) (Z (Fin.castAdd s)) := by
    rw [he]
    exact (h.2.2 _).coeffs
  exact ht.in_grade (Eventually.of_forall fun i => (h.2.1 i).1.2.2.2.1.pivot_bound hd)

theorem normalizedGraphs.multiplier (h : normalizedGraphs d l s q c G Ω Z) (hd : d.valid)
    (hl : l.r = s+1) (hi : l.i = d.a) :
    Tendsto (fun i => (G i).ξ) atTop (𝓝 ((Z (Fin.castAdd s)).coeff d.L)) :=
  ((h.pivot hd).coeffs d.L).congr' (Eventually.of_forall fun i =>
    graph_leading hd (by omega) hi (h.1.1 i).1.ne (h.2.1 i).1)

theorem boundaryZeros : BoundaryZeros := by
  intro d l s hd hl hs q c G Ω Z B h hB
  obtain ⟨⟨F,hF,hf⟩,hb,hp⟩ := hB
  have ht :
    Tendsto (fun i => sc (F i)) atTop (𝓝 (sc B)) := hf.linear scMap
  have hpos := sc_positive hb hp
  have hval (i : ℕ) := boundaryValues d l s hd hl hs _ _ _ _ (h.1.1 i) (h.2.1 i).1 (hF i)
  have hi : l.i = d.a := by
    by_contra hn
    obtain ⟨i,hi⟩ := (ht.eventually_ne hpos.ne').exists
    exact hi ((hval i).1 hn)
  have hv (i : ℕ) := (hval i).2 hi
  let ξ := (Z (Fin.castAdd s)).coeff d.L
  have hx : Tendsto (fun i => (G i).ξ) atTop (𝓝 ξ) := h.multiplier hd hl hi
  have hc : B.coeff (2*d.L) = sign d.L * ξ^2 := tendsto_nhds_unique (hf.coeffs _)
    (((h.1.2.1.pow d.L).mul (hx.pow 2)).congr' (Eventually.of_forall fun i => (hv i).2.2.2.symm))
  have he : sc B = B.coeff (2*d.L) * sign d.L := tendsto_nhds_unique ht
    (((hf.coeffs _).mul_const _).congr' (Eventually.of_forall fun i => by
      simp only [(hv i).2.2.2,(hv i).2.2.1];ring))
  have hy : sc B = ξ^2 := by rw [he,hc,mul_right_comm,sign_sq,one_mul]
  have hn : ξ ≠ 0 := by intro e;rw [hy,e] at hpos;norm_num at hpos
  have hk : B.natDegree ≤ 2*d.L :=
    (hf.coeffs.in_grade (Eventually.of_forall fun i => (hv i).2.1)).1
  exact ⟨hi,hx.eventually_ne hn,hpos,⟨ξ,hn,hx,hc,hy⟩,
    zeros_of_boundary ((Nat.zero_le _).trans_lt hd.a_lt_L) hk he hp⟩

end CriticalFeedback.Dilation
