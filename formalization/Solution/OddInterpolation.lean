module

public import Solution.OddVandermonde

/-! # Simultaneous interpolation at all the opposite pairs -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem real_bound_of_ratio {f : ℕ → ℝ} {b : ℂ} {k : ℕ} (ht : Tendsto ρ atTop (𝓝[>] 0))
    (hf : Tendsto (fun i => (f i:ℂ)/(ρ i:ℂ)^k) atTop (𝓝 b)) :
    IsBigO atTop f (fun i => (ρ i)^k) := by
  have hn : ∀ᶠ i in atTop, (ρ i:ℂ)^k = 0 → (f i:ℂ) = 0 :=
    (ht.eventually eventually_mem_nhdsWithin).mono fun i hi he =>
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0 < ρ i from hi).ne') he).elim
  have hh := isBigO_of_div_tendsto_nhds (f := fun i => (f i:ℂ)) (g := fun i => (ρ i:ℂ)^k) hn b hf
  apply IsBigO.of_norm_left
  apply IsBigO.of_norm_right
  simpa only [← Complex.ofReal_pow,Complex.norm_real] using hh.norm_left.norm_right

theorem odd_expand_seq (ha : 1 ≤ a) (hg : e.ok a) (he : Even e.ℓ)
    (ht : Tendsto ρ atTop (𝓝[>] 0)) (hv : ∀ᶠ i in atTop, (v i).core.ok e) :
    ∃ B : ℕ → Fin e.ℓ → ℝ, ∀ᶠ i in atTop,
      scaledOddY a e (v i) (ρ i) = ∑ k, C (B i k) * scaledOdd a e (ρ i) k := by
  have h (i : ℕ) : ∃ B : Fin e.ℓ → ℝ, 0 < ρ i ∧ (v i).core.ok e →
      scaledOddY a e (v i) (ρ i) = ∑ k, C (B k)*scaledOdd a e (ρ i) k := by
    by_cases hx : 0 < ρ i ∧ (v i).core.ok e
    · obtain ⟨b,hb⟩ := scaledOddY_expand ha hg he hx.2 hx.1
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun hy => (hx hy).elim⟩
  choose B hB using h
  exact ⟨B,((ht.eventually eventually_mem_nhdsWithin).and hv).mono hB⟩

theorem oddInterpolation : OddInterpolation := by
  intro a e l ρ v α z w ha hg hl hrig ht hc hv hn hi hz H₀
  have hh : H₀ ≠ 0 := div_ne_zero (hl.hSharp_ne ha hg hrig) (mu_pos _).ne'
  obtain ⟨B,hB⟩ := odd_expand_seq ha hg hrig.1 ht hv
  let A (n : ℕ) (i : Fin (e.ℓ+1)) (k : Fin e.ℓ) :=
    atC (scaledOdd a e (ρ n) k) (z i n)
  let x (n : ℕ) (k : Fin e.ℓ) := (B n k:ℂ)/(ρ n:ℂ)^(2*r a+1)
  let L (i : Fin (e.ℓ+1)) := -(H₀:ℂ) * (α i)^(2*r a+1)
  have ha' (i k) : Tendsto (fun n => A n i k) atTop (𝓝 (α i ^ (2*k.val+1))) := by
    have he := atC_limit (scaledOdd_limit ha hg ht k) (hz i).1.1
    rw [atC_Xpow] at he
    exact he
  have hx (i) : Tendsto (fun n => ∑ k, x n k * A n i k) atTop (𝓝 (L i)) := by
    have he := (hz i).1.odd_limit (hz i).2.1 hc ha ht (hz i).2.2
    refine he.congr' ?_
    filter_upwards [hB] with n he'
    rw [he',atC_sum,Finset.sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [atC_mul,atC_C,div_mul_eq_mul_div]
  obtain ⟨b,hb,he⟩ := odd_vandermonde hn hi A x L ha' hx
  exact ⟨hh,⟨B,hB,fun k => real_bound_of_ratio ht (hb k)⟩,b,he⟩

end CriticalFeedback.Reflection
