module

public import Solution.OddValues

/-! # Interpolation in a varying odd basis using the first square minor -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

open Matrix
variable {m : ℕ} {α : Fin (m+1) → ℂ}

@[expose] def oddMatrix (α : Fin (m+1) → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => α i.castSucc ^ (2*j.val+1)

theorem oddMatrix_det (hn : ∀ i, α i ≠ 0) (hi : Function.Injective (fun i => (α i)^2)) :
    (oddMatrix α).det ≠ 0 := by
  let z (i : Fin m) := α i.castSucc
  have he : oddMatrix α = diagonal z * vandermonde (fun i => z i ^ 2) := by
    ext i j
    rw [diagonal_mul,vandermonde_apply,oddMatrix,of_apply,← pow_mul,pow_succ,mul_comm]
  rw [he,det_mul,det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => hn _)
    (det_vandermonde_ne_zero_iff.mpr (hi.comp (Fin.castSucc_injective _)))

theorem recover_vector {A : ℕ → Matrix (Fin m) (Fin m) ℂ} {x : ℕ → Fin m → ℂ}
    {H : Matrix (Fin m) (Fin m) ℂ} {w : Fin m → ℂ} (hd : H.det ≠ 0)
    (ha : Tendsto A atTop (𝓝 H))
    (hx : ∀ i, Tendsto (fun n => (A n *ᵥ x n) i) atTop (𝓝 (w i))) :
    ∀ i, Tendsto (fun n => x n i) atTop (𝓝 ((H⁻¹ *ᵥ w) i)) := by
  have hi := (continuousAt_matrix_inv H
    (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hd)).tendsto.comp ha
  have hn : ∀ᶠ n in atTop, (A n).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp ha).eventually_ne hd
  intro i
  have ht : Tendsto (fun n => ((A n)⁻¹ *ᵥ A n *ᵥ x n) i) atTop (𝓝 ((H⁻¹ *ᵥ w) i)) := by
    unfold mulVec dotProduct
    refine tendsto_finsetSum univ fun j _ => ?_
    exact ((continuous_apply_apply i j).continuousAt.tendsto.comp hi).mul (hx j)
  exact ht.congr' (hn.mono fun n h => by
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),one_mulVec])

theorem odd_vandermonde (hn : ∀ i, α i ≠ 0) (hi : Function.Injective (fun i => (α i)^2))
    (A : ℕ → Fin (m+1) → Fin m → ℂ) (x : ℕ → Fin m → ℂ) (L : Fin (m+1) → ℂ)
    (ha : ∀ i k, Tendsto (fun n => A n i k) atTop (𝓝 (α i ^ (2*k.val+1))))
    (hx : ∀ i, Tendsto (fun n => ∑ k, x n k * A n i k) atTop (𝓝 (L i))) :
    ∃ b : Fin m → ℂ, (∀ k, Tendsto (fun n => x n k) atTop (𝓝 (b k))) ∧
      ∀ i, (∑ k, b k * (α i)^(2*k.val+1)) = L i := by
  let B n : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => A n i.castSucc j
  have hb : Tendsto B atTop (𝓝 (oddMatrix α)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ha i.castSucc j
  have ht := recover_vector (x := x) (w := fun i => L i.castSucc) (oddMatrix_det hn hi)
    hb (fun i => (hx i.castSucc).congr' (Eventually.of_forall fun n =>
      sum_congr rfl fun k _ => mul_comm _ _))
  exact ⟨_,ht,fun i => tendsto_nhds_unique
    (tendsto_finsetSum univ fun k _ => (ht k).mul (ha i k)) (hx i)⟩

end CriticalFeedback.Reflection
