module

public import Solution.PivotNodes

/-! # Identification of the limiting pivot in fixed grade -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

theorem pivotLimit : PivotLimit := by
  intro d l s hd hl hs q c G Ω Z B h hb
  obtain ⟨hi,_,_,⟨ξ,hξ,hx,_,_⟩,hz⟩ := boundaryZeros d l s hd hl hs q c G Ω Z B h hb
  let w := Z (Fin.castAdd s)
  have hw := h.pivot hd
  have ht : w.coeff d.L = ξ := tendsto_nhds_unique (h.multiplier hd hl hi) hx
  have hn : w ≠ 0 := by intro e;rw [e,coeff_zero] at ht;exact hξ ht.symm
  obtain ⟨p,hp⟩ := h.entries hd hl hs hb hw hn hx
  have hh := bigH_limit h.1 hw hn (fun i => (h.2.1 i).1.2.1) hp
  have hu (i : Fin d.L) : axis w (gaussNode i) = 0 :=
    pivot_node hξ (norm_limit h hl hw hx hh) (cofactor_limit h.1 hb hw hh) _
      (hz _ (P_node i))
  have he := pivot_unique ((Nat.zero_le _).trans_lt hd.a_lt_L) hw.1 hu
  rw [ht] at he
  refine ⟨?_,ξ,hξ,he ▸ hw⟩
  rw [hl]
  exact entry_bound hp

end CriticalFeedback.Dilation
