module

public import Solution.RowInputs

/-! # Uniform estimates from the four endpoint identities -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size}

theorem A_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z → normV z.v.rows.A ≤ B := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨B,hb,ht⟩ := weighted_estimate hd hm hw (nA (layout d))
  have he := coeffNorm_nonneg (E d)
  refine ⟨B*(coeffNorm (E d)+1),by positivity,?_⟩
  intro γ z hz
  have h := ht _ _ hz _ (atA _) 1 zero_le_one (by
    rw [(weightedTests d hd hm _ _ hz w hw).1 _ le_rfl,abs_zero,one_mul]
    exact normV_nonneg _)
  rwa [hz.contr_A hd hm] at h

theorem B_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z → normV z.v.rows.B ≤ B*(1+|γ|) := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  let s := layout d
  let k := nB s
  obtain ⟨B,hb,ht⟩ := row_estimate hd hm hw k (P := 1) (fun i => by simp)
  obtain ⟨M,hM,hl⟩ := moment_apply_bound w s.n s.H (2*k+yDef d) (k+1)
  obtain ⟨R,hR,hr⟩ := parity_bound hd hm
  have he := coeffNorm_nonneg (E d)
  refine ⟨B*(coeffNorm (E d)+2*M*R),by positivity,?_⟩
  intro γ z hz
  have hy := hz.row_hyp hd hm hw (atB _)
  have hu := (endpoints d hd hm _ _ _ hz).2.1
  have h := ht _ _ hy (2*M*R*|γ|) (by positivity) (by
    rw [rowMoment,one_mul]
    change |momentAt d w (test (variation z.v.R z.v.S) z.v.Bstar (deriv z.v.Bstar 1))| ≤ _
    rw [hz.B_moment hd hm hw,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₀ := hl _ _ hu hy.gy
    rw [deriv_succ] at h₀
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr _ _ hz).1 hM.le) (normV_nonneg _))
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*|γ|)).trans_eq (by ring))
  rw [hz.contr_B hd hm] at h
  apply h.trans
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hb.le
  nlinarith [mul_nonneg he (abs_nonneg γ),mul_pos hM hR]

theorem C_estimate (hd : d.valid) (hm : d.moving) :
    ∃ B T : ℝ, 0 < B ∧ 0 < T ∧ ∀ γ z, second d γ false z →
      normV z.v.rows.C ≤ B*(contractions z.v.U z.v.rows.C (nC (layout d)) + T*normV z.v.S^lam d) := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨B,hb,ht⟩ := weighted_estimate hd hm hw (nC (layout d))
  obtain ⟨M,hM,hl⟩ := boundaryBound d hd hm
  refine ⟨B,(|(weightP d).coeff 1|+1)*M,hb,by positivity,?_⟩
  intro γ z hz
  have hs := normV_nonneg z.v.S
  have hc := normV_nonneg z.v.rows.C
  apply ht _ _ hz _ (atC _) _ (by positivity)
  have h := (weightedTests d hd hm _ _ hz w hw).2.2.2.2.2
  rw [show deriv z.v.rows.C (nC (layout d)) = z.v.Cstar from rfl,h,abs_mul]
  apply (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hl _ _ hz) (abs_nonneg _)
    (by positivity)).trans_eq
  ring

theorem D_estimate (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      normV z.v.rows.D ≤ B*contractions z.v.U z.v.rows.D (nD (layout d)) := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  obtain ⟨B,hb,ht⟩ := weighted_estimate hd hm hw (nD (layout d))
  refine ⟨B,hb,?_⟩
  intro γ z hz
  have h := ht _ _ hz _ (atD _) 0 le_rfl (by
    rw [(weightedTests d hd hm _ _ hz w hw).2.1 _ le_rfl,abs_zero,zero_mul])
  rwa [add_zero] at h

end CriticalFeedback.Dilation.Move

