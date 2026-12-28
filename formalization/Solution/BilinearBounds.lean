module

public import Solution.RowEstimate

/-! # Uniform bounds for polynomial contractions on fixed grades -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback
namespace Dilation

@[simp] theorem coeffNorm_neg (p : RPoly) : coeffNorm (-p) = coeffNorm p := by
  simpa using coeffNorm_scale (-1) p

@[simp] theorem coeffNorm_X_mul (p : RPoly) : coeffNorm (X*p) = coeffNorm p := by
  apply (sq_eq_sq₀ (coeffNorm_nonneg _) (coeffNorm_nonneg _)).mp
  have h : (X*p).natDegree ≤ p.natDegree+1 := natDegree_mul_le.trans (by simp [add_comm])
  rw [coeffNorm_sq h,coeffNorm_sq le_rfl,coeffDot,coeffDot,sum_range_succ']
  simp only [coeff_X_mul,coeff_X_mul_zero,zero_mul,add_zero]

variable {n : ℕ}

@[expose] def unitRow (Y : Vec n) := scaleV (C (normV Y)⁻¹) Y

theorem unitRow_le (Y : Vec n) : normV (unitRow Y) ≤ 1 := by
  rw [unitRow,normV_scale,abs_inv,abs_of_nonneg (normV_nonneg _)]
  by_cases h : normV Y = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

theorem scale_unitRow (Y : Vec n) : scaleV (C (normV Y)) (unitRow Y) = Y := by
  by_cases h : normV Y = 0
  · rw [normV_eq_zero.mp h,unitRow,scaleV_zero_vec,scaleV_zero_vec]
  rw [unitRow,scaleV_comm,unscaleV h]

theorem bilinear_bound (a b : ℕ) (F : Vec n → Vec n → ℝ)
    (hs : ∀ U Y c e, 0 ≤ c → 0 ≤ e →
      F (scaleV (C c) U) (scaleV (C e) Y) = c*e*F U Y)
    (ht : ∀ {u y U Y}, vlim a u U → vlim b y Y →
      Tendsto (fun i => F (u i) (y i)) atTop (𝓝 (F U Y))) :
    ∃ B : ℝ, 0 < B ∧ ∀ U Y, gradeV a U → gradeV b Y →
      F U Y ≤ B*normV U*normV Y := by
  let T := {p : Vec n × Vec n // gradeV a p.1 ∧ gradeV b p.2 ∧ normV p.1 ≤ 1 ∧ normV p.2 ≤ 1}
  obtain ⟨B,hb,h⟩ := compact_bound (fun p : T => F p.val.1 p.val.2) (by
    intro x
    obtain ⟨φ,U,hφ,hu⟩ := normV_compact zero_lt_one (fun i => (x i).property.1)
      (fun i => (x i).property.2.2.1)
    obtain ⟨ψ,Y,hψ,hy⟩ := normV_compact zero_lt_one (fun i => (x (φ i)).property.2.1)
      (fun i => (x _).property.2.2.2)
    exact ⟨_,_,hφ.comp hψ,ht (hu.along hψ) hy⟩)
  refine ⟨B,hb,fun U Y hu hy => ?_⟩
  have he := h ⟨(unitRow U,unitRow Y),hu.scale _,hy.scale _,unitRow_le _,unitRow_le _⟩
  calc
    _ = normV U * normV Y * F (unitRow U) (unitRow Y) := by
      rw [← hs _ _ _ _ (normV_nonneg _) (normV_nonneg _),scale_unitRow,scale_unitRow]
    _ ≤ normV U * normV Y * B := mul_le_mul_of_nonneg_left he
      (mul_nonneg (normV_nonneg _) (normV_nonneg _))
    _ = _ := by ring

theorem apply_bound (n a b j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ U Y : Vec n, gradeV a U → gradeV b Y →
      coeffNorm (applyV U (deriv Y j)) ≤ B*normV U*normV Y := by
  apply bilinear_bound a b (fun U Y : Vec n => coeffNorm (applyV U (deriv Y j)))
  · intro U Y c e hc he
    rw [deriv_scale,scaleV_applyV,applyV_scaleV,coeffNorm_scale,coeffNorm_scale,
      abs_of_nonneg hc,abs_of_nonneg he,mul_assoc]
  exact fun hu hy => Converges.coeffNorm (hu.apply (hy.deriv j))

theorem part_bound (n a π : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ U : Vec n, gradeV a U → isometry U → normV (part π U) ≤ B := by
  let T := {U : Vec n // gradeV a U ∧ isometry U}
  obtain ⟨B,hb,h⟩ := compact_bound (fun x : T => normV (part π x.val)) (by
    intro x
    obtain ⟨φ,U,hφ,hu⟩ := isometry_compact (fun i => (x i).property.1)
      (fun i => (x i).property.2)
    exact ⟨_,_,hφ,(hu.part π).norm⟩)
  exact ⟨B,hb,fun U hu hi => h ⟨U,hu,hi⟩⟩

namespace Move

theorem moment_apply_bound {d : Size} (w : Fin (ell d) → ℝ) (n a b j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ U Y : Vec n, gradeV a U → gradeV b Y →
      |momentAt d w (K d * applyV U (deriv Y j))| ≤ B*normV U*normV Y := by
  apply bilinear_bound a b (fun U Y : Vec n => |momentAt d w (K d * applyV U (deriv Y j))|)
  · intro U Y c e hc he
    rw [deriv_scale,scaleV_applyV,applyV_scaleV,mul_left_comm (K d),mul_left_comm (K d),
      moment_scale,moment_scale,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg he,mul_assoc]
  exact fun hu hy => (moment_limit ((Converges.constant _).prod (hu.apply (hy.deriv j)))).abs

end Move
end Dilation
end CriticalFeedback

