module

public import Solution.ShiftTable

/-! # Degrees, leading coefficients and exact insertion of shift symbols -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n k j : ℕ} {q : ℝ} {p : RPoly} {U Y : Vec n} {A : Form n}
  {s : Lists} {x : Sample s}

theorem psi_monic (j : ℕ) : (ψ j).Monic ∧ (ψ j).natDegree = 2*j := by
  have h : (X^2-1 : RPoly).Monic := by simpa using monic_X_pow_sub_C (1:ℝ) (by decide : 2 ≠ 0)
  have he : (X^2-1 : RPoly).natDegree = 2 := by simpa using natDegree_X_pow_sub_C (n := 2) (1:ℝ)
  exact ⟨h.pow _,by rw [ψ,natDegree_pow,he,mul_comm]⟩

theorem difference_monic : (X-1 : RPoly).Monic ∧ (X-1 : RPoly).natDegree = 1 :=
  ⟨by simpa using monic_X_sub_C (1:ℝ),by simpa using natDegree_X_sub_C (1:ℝ)⟩

theorem topG_monic (s : Lists) : (topG s).Monic ∧ (topG s).natDegree = s.g := by
  obtain ⟨hm,hd⟩ := psi_monic (nC s)
  rw [topG]
  split
  · exact ⟨hm,hd.trans (by unfold nC;omega)⟩
  refine ⟨difference_monic.1.mul hm,?_⟩
  rw [difference_monic.1.natDegree_mul hm,difference_monic.2,hd]
  unfold nC
  omega

theorem plus_monic (hk : 1 ≤ k) :
    (plus k).Monic ∧ (plus k).natDegree = k ∧ (plus k).coeff 0 = 0 := by
  rw [plus]
  split
  · obtain ⟨hm,hd⟩ := psi_monic (k/2-1)
    rw [mul_assoc]
    have hh := difference_monic.1.mul hm
    refine ⟨monic_X.mul hh,?_,coeff_X_mul_zero _⟩
    rw [monic_X.natDegree_mul hh,natDegree_X,difference_monic.1.natDegree_mul hm,
      difference_monic.2,hd]
    omega
  obtain ⟨hm,hd⟩ := psi_monic (k/2)
  refine ⟨monic_X.mul hm,?_,coeff_X_mul_zero _⟩
  rw [monic_X.natDegree_mul hm,natDegree_X,hd]
  omega

theorem full_apply (hp : p.Monic) (hd : p.natDegree = k) (h : ∀ i < k, applyV U (step q Y i) = 0) :
    applyV U (action q p Y) = applyV U (step q Y k) := by
  rw [action_apply h hd.le,← hd,hp.coeff_natDegree,map_one,one_mul]

theorem low_apply (hp : p.natDegree < k) (h : ∀ i < k, applyV U (step q Y i) = 0) :
    applyV U (action q p Y) = 0 := by
  rw [action_apply h hp.le,coeff_eq_zero_of_natDegree_lt hp,map_zero,zero_mul]

theorem action_sum (q : ℝ) (p : RPoly) (Y : Vec n) :
    action q p Y = ∑ j ∈ range (p.natDegree+1), C (p.coeff j) • step q Y j := by
  funext i
  simp [action]

theorem action_insert (h : ∀ i, i ≤ p.natDegree → p.coeff i ≠ 0 → insertV A (step q Y i) = 0) :
    insertV A (action q p Y) = 0 := by
  rw [action_sum,insertV,sum_vecMul]
  apply sum_eq_zero
  intro i hi
  rw [smul_vecMul]
  by_cases hp : p.coeff i = 0
  · simp [hp]
  rw [← insertV,h i (Nat.le_of_lt_succ (mem_range.mp hi)) hp,smul_zero]

theorem plus_eval (hx : sampleAt s q x) (hs : s.valid) :
    applyV (covector s q x) (action q (plus s.f) x.rows.F) = C x.α * X^s.f * x.J := by
  obtain ⟨hp,hd,_⟩ := plus_monic hs.1
  rw [full_apply hp hd hx.F,hx.J]

theorem top_eval (hx : sampleAt s q x) :
    applyV (covector s q x) (action q (topG s) x.rows.G) = C x.β * X^s.g * x.W := by
  obtain ⟨hp,hd⟩ := topG_monic s
  rw [full_apply hp hd hx.G,hx.W]

theorem shiftedSymbol : ShiftedSymbol := by
  intro d hd hm
  have hs := valid hd hm
  obtain ⟨hp,hf,hc⟩ := plus_monic hs.1
  refine ⟨hp,hf,hc,?_⟩
  intro q x hq hx
  refine ⟨action_insert ?_,plus_eval hx hs⟩
  intro i hi hn
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := deletionIdentity _ _ _ hs hq hx
  exact he i (Nat.one_le_iff_ne_zero.mpr (fun h => hn (h ▸ hc))) (hi.trans_eq hf)

end CriticalFeedback.Dilation.Move
