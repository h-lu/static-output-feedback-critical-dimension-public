module

public import Solution.SignSums

/-! # Weighted recovery starting one order above the B endpoint -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

@[simp] theorem deriv_zero_row (j : ℕ) : deriv (0 : Vec n) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [deriv_succ,ih]
    exact funext fun _ => map_zero derivative

@[simp] theorem part_zero_sqV (Y : Vec n) : part 0 (sqV Y) = Y :=
  funext fun i => evenPart_sqSub (Y i)

@[simp] theorem part_one_sqV (Y : Vec n) : part 1 (sqV Y) = 0 :=
  funext fun i => oddPart_sqSub (Y i)

namespace Move
variable {d : Size} {w : Fin (ell d) → ℝ} {γ : ℕ → ℝ} {a : ℕ → SecondData (layout d)}
  {z : LastData (layout d)}

theorem lastAlong.U_limit (h : lastAlong d γ a z) :
    vlim (layout d).h (fun i => (a i).v.U) (sqV z.R) := by
  have ht := h.2.2.1.square.add (h.unscaled.square.mul (Converges.constant X))
  have hz : sqV (0 : Vec (layout d).n) = 0 := by funext i; simp [sqV]
  rw [hz,scaleV_zero_vec,add_zero] at ht
  exact (ht.congr (y := fun i => (a i).v.U) (fun i => (parts_vec _).symm)).regrade
    (fun i => (h.2.1 i).2.Ugrade)

theorem lastAlong.B_hyp (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) (hw : nodes d w) :
    RowHyp d w (nB (layout d)) (sqV z.R) z.B := by
  have he := fun i => ((h.2.1 i).2.row_hyp hd hm hw (atB _)).scale (γ i)⁻¹
  exact RowHyp.limit h.U_limit (h.2.2.2.2.1.regrade (fun i => (he i).gy)) he

theorem lastAlong.B_vanish (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving)
    (hw : nodes d w) (he : applyV z.R z.Bnext = 0) : z.B = 0 := by
  have hh := h.B_hyp hd hm hw
  have hk : RowHyp d w (nB (layout d)+1) (sqV z.R) z.B := by
    refine ⟨hh.iso,hh.gu,hh.gy.mono (by omega),hh.lower.next ?_,
      fun j hj => hh.higher j (by omega)⟩
    rw [part_zero_sqV,part_one_sqV,applyV_comm (0 : Vec _),applyV_zero]
    exact ⟨h.B_kills hd hm _ le_rfl,rfl⟩
  apply hk.recover hd hm hw (hw.weight_pos hd hm)
  · rw [part_zero_sqV];exact he
  · rw [part_one_sqV,applyV_comm,applyV_zero]
  exact hh.higher _ (Nat.lt_succ_self _)

theorem lastInduction : LastInduction := by
  intro d hd hm _ ho z hz w hw
  have hg := hz.infinity_grade hd hm ho
  obtain ⟨γ,a,h⟩ := hz
  constructor
  · intro j hj
    have ht := (h.B_hyp hd hm hw).higher j hj
    rw [rowMoment,part_zero_sqV,part_one_sqV] at ht
    exact ht
  intro b r hr hb
  have he : applyV z.R z.Bnext = 0 := by
    apply (hg.mono (by omega : (ell d:ℤ)-2 ≤ (ell d:ℤ)-1)).eval_zero hw.1
    intro i
    have hi := (hr i).2.2.1
    rw [hb,Pi.zero_apply,residue,eq_comm,div_eq_zero_iff] at hi
    exact hi.resolve_right (hw.deriv hd hm i)
  have hB := h.B_vanish hd hm hw he
  exact ⟨he,fun j => by rw [hB,deriv_zero_row,applyV_zero],hB⟩

end Move
end CriticalFeedback.Dilation
