module

public import Solution.PeakPairs

/-! # The monic endpoint symbols and the companion symbol on the first row -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℕ → ℝ} {x : ℕ → Sample s} {v : Values s}

theorem inputs.topG (h : inputs s q x v) (hs : s.valid) :
    moduloLower s.dG (below v.rows.C (nC s) ⊔ below v.rows.D (nD s))
      (fun i => action (q i) (Move.topG s) (x i).rows.G)
      (scaleV (X^s.g) (sqV v.Cstar + scaleV X (sqV v.Dstar))) := by
  rcases Nat.even_or_odd s.g with hg|hg
  · obtain ⟨hg',hn,_⟩ := g_even hs hg
    rw [Move.topG,ite_eq_left (Nat.even_iff.mp hg),Values.Cstar,Values.Dstar,hn,hg']
    apply ((h.evenG hs hg).effect (signal_ψ 0 _) (signal_ψ 1 _) le_sup_left le_sup_right).congr
    rw [peaks_same _ (c := 1) (by field_simp) (by field_simp),map_one,one_mul]
  obtain ⟨hg',hn⟩ := g_odd hg
  rw [Move.topG,Nat.odd_iff.mp hg,ite_eq_right one_ne_zero,Values.Cstar,Values.Dstar,hn,hg']
  apply ((h.oddG hg).effect (diff_even _) (diff_odd _) le_sup_right le_sup_left).congr
  rw [peaks_step _ (c := 1) (by rw [pow_succ];field_simp) (by rw [pow_succ];field_simp),
    map_one,one_mul]

theorem inputs.shift_oddF (h : inputs s q x v) (hf : Odd s.f) :
    moduloLower s.dF (below v.rows.A (nA s) ⊔ below v.rows.B (nB s))
      (fun i => action (q i) (X*ψ (nA s)) (x i).rows.F)
      (halfPower (s.f-1) (sqV v.Bstar + scaleV X (sqV v.Astar))) := by
  obtain ⟨hf',hn⟩ := f_odd hf
  rw [Values.Astar,Values.Bstar,hn,hf',Nat.add_sub_cancel]
  apply ((h.oddF hf).effect (signal_ψ 0 _).shift (signal_ψ 1 _).shift le_sup_right le_sup_left).congr
  exact peaks_same _ (by simp only [pow_succ];norm_num)
    (by simp only [pow_succ];norm_num) _ _

theorem endpointSymbols : EndpointSymbols := by
  intro s q x v hs h
  dsimp only
  refine ⟨?_,?_,h.topG hs⟩
  · intro hf
    obtain ⟨hf',hn⟩ := f_even hs hf
    have ht := h.evenF hs hf
    rw [Values.Astar,Values.Bstar,hn,hf',Nat.add_sub_cancel,
      show 2*(nB s+1)-1 = 2*nB s+1 by omega]
    constructor
    · apply (ht.effect (signal_ψ 0 _) ((signal_ψ 1 (nB s+1)).vanish (Nat.lt_succ_self _) (nB s))
        le_sup_left le_sup_right).congr
      rw [zero_div,peak_zero,add_zero,peak_eq _ _ (c := 1) (by field_simp),map_one,one_mul,add_zero]
    apply (ht.effect ((square_even (nB s)).vanish (Nat.lt_succ_self _) (nB s+1))
      (square_odd _) le_sup_left le_sup_right).congr
    rw [zero_div,peak_zero,zero_add,peak_eq _ _ (c := 1)
      (by rw [pow_add];norm_num;field_simp),map_one,one_mul]
  intro hf
  refine ⟨?_,h.shift_oddF hf⟩
  obtain ⟨hf',hn⟩ := f_odd hf
  rw [Values.Astar,Values.Bstar,hn,hf',Nat.add_sub_cancel]
  apply ((h.oddF hf).effect (signal_ψ 0 _) (signal_ψ 1 _) le_sup_right le_sup_left).congr
  exact peaks_opposite _ (by rw [pow_succ];field_simp) (by rw [pow_succ];field_simp) _ _

end CriticalFeedback.Dilation.Move
