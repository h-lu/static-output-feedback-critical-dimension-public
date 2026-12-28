module

public import Solution.EulerRows

/-! # Products of dilation symbols and their parity-dependent leading terms -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move

@[expose] def Signal (π : ℕ) (p : ℝ → RPoly) (d j : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, k%2 = π →
    Tendsto (fun q => (p q).eval (q^k) / δ q^d) (𝓝[≠] (-1:ℝ)) (𝓝 (c*(k:ℝ)^j))

variable {π d j e l : ℕ} {c r : ℝ} {p f : ℝ → RPoly}

theorem Signal.prod (hp : Signal π p d j c) (hf : Signal π f e l r) :
    Signal π (fun q => p q*f q) (d+e) (j+l) (c*r) := by
  intro k hk
  simp only [eval_mul,pow_add,← div_mul_div_comm]
  rw [mul_mul_mul_comm c]
  exact (hp k hk).mul (hf k hk)

theorem Signal.pow (hp : Signal π p d j c) (a : ℕ) :
    Signal π (fun q => p q ^ a) (d*a) (j*a) (c^a) := by
  intro k hk
  simp only [eval_pow,pow_mul,← div_pow,← mul_pow]
  exact (hp k hk).pow a

theorem Signal.vanish (hp : Signal π p d j c) (he : e < d) (l : ℕ) :
    Signal π p e l 0 := by
  intro k hk
  have h : Tendsto (fun q : ℝ => q) (𝓝[≠] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds
  have ht := (hp k hk).mul ((delta_limit h).pow (d-e))
  rw [zero_pow (by omega : d-e ≠ 0),mul_zero] at ht
  rw [zero_mul]
  apply ht.congr'
  filter_upwards [valid_near] with q hq
  have hd : δ q^d = δ q^e * δ q^(d-e) := by rw [← pow_add,Nat.add_sub_of_le he.le]
  rw [hd]
  field_simp [hq.delta]

theorem signal_ψ (π j : ℕ) : Signal π (fun _ => ψ j) j j 1 := by
  intro k _
  simp only [ψ,eval_pow,eval_sub,eval_X,eval_one,← div_pow,one_mul,← pow_mul,mul_comm k 2]
  exact (double_limit k).pow j

theorem signal_X (π : ℕ) : Signal π (fun _ => X) 0 0 ((-1)^π) := by
  intro k hk
  have ht : Tendsto (fun q : ℝ => q) (𝓝[≠] (-1)) (𝓝 (-1)) := nhdsWithin_le_nhds
  have he : (-1:ℝ)^k = (-1)^π := by
    rcases Nat.even_or_odd k with h|h
    · rw [h.neg_one_pow,← hk,Nat.even_iff.mp h,pow_zero]
    rw [h.neg_one_pow,← hk,Nat.odd_iff.mp h,pow_one]
  simp only [eval_X,pow_zero,div_one,mul_one,← he]
  exact ht.pow k

theorem signal_delta (π : ℕ) : Signal π (fun q => C (δ q)) 1 0 1 := by
  intro k _
  simp only [eval_C,pow_one,pow_zero,one_mul]
  exact tendsto_const_nhds.congr' (valid_near.mono fun q hq => (div_self hq.delta).symm)

theorem signal_even : Signal 0 (fun _ => X-1) 1 1 (1/2) := by
  intro k hk
  simp only [eval_sub,eval_X,eval_one,pow_one]
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact even_limit (Nat.even_iff.mpr hk)

theorem signal_odd : Signal 1 (fun _ => X-1) 0 0 (-2) := by
  intro k hk
  simp only [eval_sub,eval_X,eval_one,pow_zero,div_one,mul_one]
  exact (odd_limit (Nat.odd_iff.mpr hk)).mono_left nhdsWithin_le_nhds

end CriticalFeedback.Dilation.Move
