module

public import Solution.EndpointSymbols

/-! # Shifted endpoint symbols including the single-shift boundary case -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℕ → ℝ} {x : ℕ → Sample s} {v : Values s}

theorem inputs.plusF (h : inputs s q x v) (hs : s.valid) :
    moduloLower s.dF (below v.rows.A (nA s) ⊔ below v.rows.B (nB s))
      (fun i => action (q i) (plus s.f) (x i).rows.F)
      (halfPower (s.f-1) (sqV v.Bstar + scaleV X (sqV v.Astar))) := by
  rcases Nat.even_or_odd s.f with hf|hf
  · obtain ⟨hf',hn⟩ := f_even hs hf
    rw [plus,ite_eq_left (Nat.even_iff.mp hf),mul_assoc,Values.Astar,Values.Bstar,hn,hf',
      show 2*(nB s+1)/2-1 = nB s by omega,show 2*(nB s+1)-1 = 2*nB s+1 by omega]
    apply ((h.evenF hs hf).effect (diff_even _).shift (diff_odd _).shift le_sup_left le_sup_right).congr
    exact peaks_step _ (by simp only [pow_succ];norm_num)
      (by simp only [pow_succ];norm_num;field_simp) _ _
  rw [plus,Nat.odd_iff.mp hf,ite_eq_right one_ne_zero]
  exact h.shift_oddF hf

theorem inputs.prior (h : inputs s q x v) (hs : s.valid) (hg : 2 ≤ s.g) :
    moduloLower s.dG (below v.rows.C (nC s-1) ⊔ below v.rows.D (nD s-1))
      (fun i => action (q i) (C (δ (q i))*priorG s) (x i).rows.G)
      (scaleV (C (sign s.g)) (halfPower (s.g-2) (sqV v.Cprev - scaleV X (sqV v.Dprev)))) := by
  obtain ⟨j,hj⟩ : ∃ j, nC s = j+1 := ⟨nC s-1,by unfold nC;omega⟩
  rcases Nat.even_or_odd s.g with h₀|h₁
  · obtain ⟨hg',hn,_⟩ := g_even hs h₀
    have he := h.evenG hs h₀
    rw [hj] at he
    rw [priorG,ite_eq_left (Nat.even_iff.mp h₀),sign,h₀.neg_one_pow,map_one,scaleV_one,
      Values.Cprev,Values.Dprev,hn,hg',hj,Nat.add_sub_cancel,show 2*(j+1)-2 = 2*j by omega]
    apply (he.effect (signal_ψ 0 j).shift.delta (signal_ψ 1 j).shift.delta le_sup_left le_sup_right).congr
    exact peaks_opposite _ (by simp only [pow_succ];norm_num)
      (by simp only [pow_succ];norm_num;field_simp) _ _
  obtain ⟨hg',hn⟩ := g_odd h₁
  have he := h.oddG h₁
  rw [hj] at he
  rw [priorG,Nat.odd_iff.mp h₁,ite_eq_right one_ne_zero,mul_assoc X,sign,h₁.neg_one_pow,
    Values.Cprev,Values.Dprev,hn,hg',hj,Nat.add_sub_cancel,Nat.add_sub_cancel,
    show 2*(j+1)+1-2 = 2*j+1 by omega]
  apply (he.effect (diff_even j).shift.delta (diff_odd j).shift.delta le_sup_right le_sup_left).congr
  rw [peaks_step_opposite _ (c := -(1/2)) (by simp only [pow_succ];norm_num)
    (by simp only [pow_succ];norm_num;field_simp),halfPower,scaleV_mul,map_neg,map_neg,map_one]
  simp

theorem inputs.plusG (h : inputs s q x v) (hs : s.valid) :
    moduloLower s.dG (below v.rows.C (nC s-1) ⊔ below v.rows.D (nD s-1))
      (fun i => action (q i) (C (δ (q i))*plus s.g) (x i).rows.G)
      (scaleV (X^(s.g-1)) (sqV v.Dprev)) := by
  rcases Nat.even_or_odd s.g with h₀|h₁
  · obtain ⟨hg,hn,hp⟩ := g_even hs h₀
    obtain ⟨j,hj⟩ : ∃ j, nC s = j+1 := ⟨nC s-1,by omega⟩
    have he := h.evenG hs h₀
    rw [hj] at he
    rw [plus,ite_eq_left (Nat.even_iff.mp h₀),mul_assoc X,Values.Dprev,hn,hg,hj,
      Nat.add_sub_cancel,show 2*(j+1)/2-1 = j by omega,show 2*(j+1)-1 = 2*j+1 by omega]
    apply (he.effect ((diff_even j).shift.delta.vanish (Nat.lt_succ_self _) j)
      (diff_odd j).shift.delta le_sup_left le_sup_right).congr
    rw [zero_div,peak_zero,zero_add,peak_eq _ _ (c := 1) (by simp only [pow_succ];norm_num;field_simp),
      map_one,one_mul]
  obtain ⟨hg,hn⟩ := g_odd h₁
  rw [plus,Nat.odd_iff.mp h₁,ite_eq_right one_ne_zero,Values.Dprev,hn,hg,Nat.add_sub_cancel,
    Nat.add_sub_cancel,show (2*nC s+1)/2 = nC s by omega]
  apply ((h.oddG h₁).effect (signal_ψ 0 _).shift.delta
    ((signal_ψ 1 (nC s)).shift.delta.vanish (Nat.lt_succ_self _) (nC s-1)) le_sup_right le_sup_left).congr
  rw [zero_div,peak_zero,add_zero,peak_eq _ _ (c := 1) (by norm_num),map_one,one_mul,add_zero]

theorem below_zero {n : ℕ} (Y : Vec n) : below Y 0 = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,_⟩
  omega

theorem shiftTable : ShiftTable := by
  intro s q x v hs h
  refine ⟨h.plusF hs,h.prior hs,h.plusG hs,?_⟩
  intro hg
  have ht := h.plusG hs
  have he : nC s = 0 ∧ nD s = 1 := by simp [nC,nD,hg]
  obtain ⟨Y,hY,hy⟩ := ht
  simp [he.1,he.2,below_zero,Values.Dprev,hg] at hy
  have hh : Y = sqV v.rows.D := sub_eq_zero.mp hy
  simpa [hg,plus,ψ,hh] using hY

end CriticalFeedback.Dilation.Move
