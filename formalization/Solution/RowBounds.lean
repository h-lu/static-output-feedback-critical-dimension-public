module

public import Solution.EndpointBounds

/-! # Uniform row bounds and the additional factor in the small column -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size}

theorem CD_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      normV z.v.rows.C ≤ B ∧ normV z.v.rows.D ≤ B := by
  obtain ⟨M,hM,ht⟩ := column_bound hd hm
  obtain ⟨P,hP,hp⟩ := parity_bound hd hm
  obtain ⟨A,T,hA,hT,ha⟩ := C_estimate hd hm
  obtain ⟨B,hB,hb⟩ := D_estimate hd hm
  refine ⟨max (A*(M+T*P)) (B*M),by positivity,?_⟩
  intro γ z hz
  obtain ⟨b,c,e,hc⟩ := hz.columns hd hm
  have h : coeffNorm b + coeffNorm c + coeffNorm e ≤ M := ht ⟨γ,z,b,c,e,hz,hc⟩
  constructor
  · apply (ha _ _ hz).trans
    rw [hc.contr_C]
    apply le_max_of_le_left
    exact mul_le_mul_of_nonneg_left (add_le_add (by linarith [coeffNorm_nonneg b])
      (mul_le_mul_of_nonneg_left (hp _ _ hz).2.2 hT.le)) hA.le
  apply (hb _ _ hz).trans
  rw [hc.contr_D]
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left (by linarith [coeffNorm_nonneg c]) hB.le)

theorem small_endpoint_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      coeffNorm (applyV z.v.S z.v.Cstar) + coeffNorm (applyV z.v.S z.v.Dstar) ≤ B*normV z.v.S := by
  obtain ⟨M,hM,h⟩ := CD_bound hd hm
  let s := layout d
  obtain ⟨A,hA,ha⟩ := apply_bound s.n s.H' (2*nC s+yDef d) (nC s)
  obtain ⟨B,hB,hb⟩ := apply_bound s.n s.H' (2*nD s+yDef d) (nD s)
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  refine ⟨(A+B)*M,by positivity,?_⟩
  intro γ z hz
  have hs := (endpoints d hd hm _ _ _ hz).2.2.1
  obtain ⟨hc,he⟩ := h _ _ hz
  have hn := normV_nonneg z.v.S
  have h₁ := ha _ _ hs (hz.row_hyp hd hm hw (atC _)).gy
  have h₂ := hb _ _ hs (hz.row_hyp hd hm hw (atD _)).gy
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hc (mul_nonneg hA.le hn)))
    (h₂.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hB.le hn)))).trans_eq (by ring)

theorem small_row_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ z, second d γ false z →
      (d.e = 1 → normV z.v.rows.C ≤ B*normV z.v.S) ∧
      (d.e = 0 → normV z.v.rows.D ≤ B*normV z.v.S) := by
  obtain ⟨M,hM,h⟩ := small_endpoint_bound hd hm
  obtain ⟨A,T,hA,hT,ha⟩ := C_estimate hd hm
  obtain ⟨B,hB,hb⟩ := D_estimate hd hm
  refine ⟨max (A*(M+T)) (B*M),by positivity,?_⟩
  intro γ z hz
  have he := small_contr hz hd hm
  have hn := normV_nonneg z.v.S
  constructor
  · intro ho
    rw [ite_eq_left ho] at he
    apply (ha _ _ hz).trans
    rw [he,lam_eq hd hm,ho,pow_one]
    apply (mul_le_mul_of_nonneg_left (add_le_add (h _ _ hz) le_rfl) hA.le).trans
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  intro ho
  rw [ite_eq_right (show d.e ≠ 1 by omega)] at he
  apply (hb _ _ hz).trans
  rw [he]
  apply (mul_le_mul_of_nonneg_left (h _ _ hz) hB.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn

theorem rowBounds : RowBounds := by
  intro d hd hm
  obtain ⟨A,hA,ha⟩ := A_bound hd hm
  obtain ⟨B,hB,hb⟩ := B_bound hd hm
  obtain ⟨M,hM,h⟩ := CD_bound hd hm
  obtain ⟨N,hN,hn⟩ := small_row_bound hd hm
  let T := A+M+M+B+N
  have h₁ : A+M+M ≤ T := by unfold T;linarith
  have h₂ : B ≤ T := by unfold T;linarith
  have h₃ : N ≤ T := by unfold T;linarith
  refine ⟨T,hN.trans_le h₃,?_⟩
  intro γ z hz
  obtain ⟨hc,he⟩ := h _ _ hz
  have hs := mul_le_mul_of_nonneg_right h₃ (normV_nonneg z.v.S)
  exact ⟨(add_le_add (add_le_add (ha _ _ hz) hc) he).trans h₁,
    (hb _ _ hz).trans (mul_le_mul_of_nonneg_right h₂ (by positivity)),
    fun ho => ((hn _ _ hz).1 ho).trans hs,fun ho => ((hn _ _ hz).2 ho).trans hs⟩

end CriticalFeedback.Dilation.Move

