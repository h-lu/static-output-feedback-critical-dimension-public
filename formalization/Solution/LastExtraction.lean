module

public import Solution.LastBounds

/-! # One subsequence for all six rows and the isometry of the surviving part -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ}

theorem coeffDot_sqSub (p : RPoly) (k : ℕ) :
    coeffDot (2*k) (sqSub p) (sqSub p) = coeffDot k p p := by
  induction k with
  | zero =>
    simp [coeffDot]
    rw [show (sqSub p).coeff 0 = p.coeff 0 from coeff_sqSub_even p 0]
  | succ k ih =>
    unfold coeffDot at ih ⊢
    rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      coeff_sqSub_odd,zero_mul,add_zero,show 2*k+1+1=2*(k+1) by omega,coeff_sqSub_even,
      sum_range_succ (n := k+1)]

theorem isometry.of_square {R : Vec n} (h : isometry (sqV R)) : isometry R := by
  intro x
  have hx : constV x = sqV (constV x) := by funext i; simp [constV,sqV]
  have ht := h x
  rw [hx,sqV_apply_sqV,coeffNorm_sq (d := 2*(applyV R (constV x)).natDegree)
    (by rw [sqSub_degree]; omega),coeffDot_sqSub,← coeffNorm_sq le_rfl] at ht
  exact ht

namespace Move
variable {d : Size} {γ : ℕ → ℝ} {a : ℕ → SecondData (layout d)} {z : LastData (layout d)}

theorem lastExtraction : LastExtraction := by
  intro d hd hm γ a hg ha
  obtain ⟨M,B,hM,hB,h⟩ := last_bounds hd hm
  obtain ⟨φ,hφ,hg'⟩ := eventually_strict (hg.eventually (eventually_ge_atTop M))
  let V (i : ℕ) (p : Fin 6 × Fin (layout d).n) :=
    lastRows d (γ (φ i)) (a (φ i)) p.1 p.2
  obtain ⟨ψ,Y,hψ,hY⟩ := compact_array (fun p => lastGrades d p.1) V
    (fun i p => (ha _).last_grades hd hm p.1 p.2) hB (fun i p =>
      (coeffNorm_le_normV _ _).trans (h _ _ (ha _) (hg' i) p.1))
  let U (j : Fin 6) : Vec (layout d).n := fun l => Y (j,l)
  have hu (j : Fin 6) : vlim (lastGrades d j)
      (fun i => lastRows d (γ (φ (ψ i))) (a (φ (ψ i))) j) (U j) :=
    fun l => hY (j,l)
  exact ⟨φ ∘ ψ,⟨U 0,U 1,U 2,U 3,U 4,U 5⟩,hφ.comp hψ,hg.comp (hφ.comp hψ).tendsto_atTop,
    fun i => ⟨abs_pos.mp (hM.trans_le (hg' (ψ i))),ha _⟩,hu 0,hu 1,hu 2,hu 3,hu 4,hu 5⟩

theorem lastAlong.unscaled (h : lastAlong d γ a z) :
    vlim (layout d).H' (fun i => (a i).v.S) 0 := by
  have hi : Tendsto (fun i => (γ i)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero,abs_inv]
    exact h.1.inv_tendsto_atTop
  have ht := h.2.2.2.1.scaled hi
  rw [map_zero,scaleV_zero] at ht
  exact ht.congr (fun i => unscaleV (h.2.1 i).1 _)

theorem lastAlong.isometry (h : lastAlong d γ a z) (hd : d.valid) (hm : d.moving) :
    Dilation.isometry z.R := by
  have ht := h.2.2.1.square.add (h.unscaled.square.mul (Converges.constant X))
  have hz : sqV (0 : Vec (layout d).n) = 0 := by funext i; simp [sqV]
  rw [hz,scaleV_zero_vec,add_zero] at ht
  have hu := ht.congr (y := fun i => (a i).v.U) (fun i => (parts_vec _).symm)
  exact (hu.isometry (fun i => (endpoints d hd hm _ _ _ (h.2.1 i).2).1)).of_square

end Move
end CriticalFeedback.Dilation
