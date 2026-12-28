module

public import Solution.LagrangeBlocks

/-! # Rational evaluation kernels and the complementary degree count -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {D k : ℕ} {q : ℝ}

theorem scaled_frame {F : Type} [Field F] {n m : ℕ} {A : Mat F n m} (h : Frame A)
    (z : Fin n → F) (hz : ∀ i, z i ≠ 0) :
    Frame (Matrix.of fun i j => A i j*z i) := by
  have he : (Matrix.of fun i j => A i j*z i) = diagonal z * A := by
    ext i j;rw [of_apply,diagonal_mul,mul_comm]
  rw [he]
  exact frame_mul_left (by rw [det_diagonal];exact prod_ne_zero_iff.mpr fun i _ => hz i) h

theorem eval_frame (hk : k ≤ D+1) (hq : validQ q) : Frame (evalBlock D k q)ᵀ := by
  exact scaled_frame ((powers_frame hk hq).map (algebraMap ℝ RF))
    (fun i => Bridge.t^i.val) (fun i => pow_ne_zero _ Bridge.t_ne)

theorem kernel_frame (D k : ℕ) (hq : validQ q) : Frame (kernelBlock D k q) := by
  have h := scaled_frame ((dual_frame D k hq).map (algebraMap ℝ RF))
    (fun i => Bridge.t^(D-i.val)) (fun i => pow_ne_zero _ Bridge.t_ne)
  simpa only [kernelBlock,Matrix.map_apply,dualPowers,diagonal_mul,powers,of_apply] using h

theorem eval_mul_kernel (D k : ℕ) (hq : validQ q) :
    evalBlock D k q * kernelBlock D k q = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have he := lagrange_sum hq (by omega : i.val+j.val < D)
  have hh := congrArg (algebraMap ℝ RF) he
  rw [map_zero,map_sum] at hh
  refine Eq.trans ?_ ((congrArg (· * Bridge.t^D) hh).trans (zero_mul _))
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [evalBlock,kernelBlock,of_apply,of_apply,mul_mul_mul_comm,← map_mul,← pow_add,
    Nat.add_sub_of_le (by omega : t.val ≤ D),add_mul,pow_add,mul_left_comm (q^_)]

theorem ker_dim {F : Type} [Field F] {n m : ℕ} {A : Mat F n m} (ha : Frame A) :
    Module.finrank F (LinearMap.ker Aᵀ.toLin') = n-m := by
  have ht := Aᵀ.toLin'.finrank_range_add_finrank_ker
  change Aᵀ.rank + _ = _ at ht
  rw [rank_transpose,show A.rank=m from ha,Module.finrank_pi,Fintype.card_fin] at ht
  omega

theorem kernel_span (hk : k ≤ D+1) (hq : validQ q) :
    spanCols (kernelBlock D k q) = LinearMap.ker (evalBlock D k q).toLin' := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply spanCols_le.mpr
    intro j
    rw [LinearMap.mem_ker,toLin'_apply]
    funext i
    exact congrFun (congrFun (eval_mul_kernel D k hq) i) j
  have hd := ker_dim (eval_frame hk hq)
  rw [transpose_transpose] at hd
  rw [hd,finrank_spanCols,show (kernelBlock D k q).rank = _ from kernel_frame D k hq]

theorem choose_complement (hk : k ≤ D+1) :
    (D+1).choose 2 = k.choose 2 + (D+1-k).choose 2 + k*(D+1-k) := by
  have he := choose2_cast (D+1)
  have h₁ := choose2_cast k
  have h₂ := choose2_cast (D+1-k)
  rw [Nat.cast_sub hk] at h₂
  zify
  rw [Nat.cast_sub hk]
  linarith

theorem complementary_sum (hk : k ≤ D+1) {I : Finset (Fin (D+1))} (hI : I.card = k) :
    (∑ i ∈ I, i.val) - k.choose 2 =
      (∑ i ∈ Iᶜ, (D-i.val)) - (D+1-k).choose 2 := by
  have he := sum_compl_add_sum I Fin.val
  rw [sum_fin_val] at he
  have hh : (∑ i ∈ Iᶜ, (D-i.val)) + ∑ i ∈ Iᶜ, i.val = (D+1-k)*D := by
    rw [← sum_add_distrib]
    have ht (i : Fin (D+1)) : D-i.val+i.val = D := Nat.sub_add_cancel (by omega)
    simp only [ht,
      sum_const,card_compl,Fintype.card_fin,hI,smul_eq_mul]
  have ht : (D+1-k)*D = 2*(D+1-k).choose 2+k*(D+1-k) := by
    have h₂ := choose2_cast (D+1-k)
    rw [Nat.cast_sub hk] at h₂
    zify
    rw [Nat.cast_sub hk]
    push_cast at h₂ ⊢
    linarith
  have := choose_complement hk
  omega

theorem complementKernel : ComplementKernel := fun D k _ hk hq =>
  ⟨lagrange_ne hq,kernel_frame D k hq,kernel_span hk hq,fun _ hi => complementary_sum hk hi⟩

end CriticalFeedback.Dilation.Move
