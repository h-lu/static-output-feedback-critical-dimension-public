module

public import Solution.FullDivided

/-! # Exact insertion of the shifted G symbol, even when the determinant vanishes -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n k : ℕ} {q : ℝ} {p : RPoly} {U Y : Vec n} {A : Form n}

theorem action_C_mul (q c : ℝ) (p : RPoly) (Y : Vec n) :
    action q (C c*p) Y = scaleV (C c) (action q p Y) := by
  funext i
  ext j
  rw [action_coeff,scaleV,coeff_C_mul,action_coeff,eval_mul,eval_C,mul_assoc]

theorem action_apply_shift (hc : p.coeff 0 = 0) (hd : p.natDegree ≤ k)
    (h : ∀ i, 1 ≤ i → i ≤ k → applyV U (step q Y i) = 0) :
    applyV U (action q p Y) = 0 := by
  rw [action_sum,applyV]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  by_cases hz : i = 0
  · simp [hz,hc]
  have he := h i (by omega) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hd)
  unfold applyV at he
  simp only [mul_left_comm _ (C (p.coeff i)),← mul_sum,he,mul_zero]

theorem action_insert_top (hp : p.Monic) (hd : p.natDegree = k) (hc : p.coeff 0 = 0)
    (h : ∀ i, 1 ≤ i → i < k → insertV A (step q Y i) = 0) :
    insertV A (action q p Y) = insertV A (step q Y k) := by
  rw [action_sum,insert_sum,sum_eq_single k]
  · rw [← hd,hp.coeff_natDegree,map_one,one_smul]
  · intro i hi hne
    by_cases hz : i = 0
    · simp [hz,hc,insertV]
    have hl := mem_range.mp hi
    change insertV A (scaleV _ _) = _
    rw [insert_scale,h _ (by omega) (by omega),scaleV_zero_vec]
  simp [hd]

theorem shiftEvaluation : ShiftEvaluation := by
  intro d hd hm
  dsimp only
  intro q x hq hx hb
  have hs := valid hd hm
  obtain ⟨hp,hg,hc⟩ := plus_monic hs.2.1
  obtain ⟨_,_,_,_,_,_,hJ,_,hW⟩ := deletionIdentity _ _ _ hs hq hx
  rw [action_C_mul,applyV_scaleV,action_apply_shift hc hg.le hx.shiftG,mul_zero,
    insert_scale,action_insert (fun i hi hn => hJ i
      (Nat.one_le_iff_ne_zero.mpr fun e => hn (e ▸ hc)) (hi.trans_eq hg)),scaleV_zero_vec,
    applyV_scaleV,full_apply hp hg hx.G,hx.W,hb,map_one,one_mul,← mul_assoc,insert_scaleM,
    insert_scale,action_insert_top hp hg hc hW,hx.MW_last hs hq hb,unscaleV hq.delta]
  exact ⟨rfl,rfl,rfl,rfl⟩

end CriticalFeedback.Dilation.Move
