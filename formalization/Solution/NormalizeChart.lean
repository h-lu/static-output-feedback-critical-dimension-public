module

public import Solution.NormalizeCore

/-! # Simultaneous rescaling of the scalar, correction and coefficient data -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
variable {a J' : ℕ} {l : Leading} {D : Nodes J'} {c W₀ P Q u Y : RPoly}
  {w Z f : RF} {lam β : ℝ}

theorem normalized_scalar (hl : lam ≠ 0)
    (h : f * stretch lam f * embed W₀ / scalar lam = scalar β * embed Y - Z*embed Q)
    (b t r : ℝ) :
    let g := scalar (b*r^2) * f
    g * stretch lam g * embed (C t*W₀) / scalar lam =
      scalar (b^2*t*r^3*β) * embed (C r*Y) - scalar (b^2*t*r^3)*Z*embed (C r*Q) := by
  dsimp only
  rw [stretch_eq hl] at h ⊢
  rw [map_mul (stretchHom hl),stretch_scalar,map_mul,map_mul,map_mul]
  simp only [← scalar_eq,scalar_pow,scalar_mul,div_eq_mul_inv] at h ⊢
  linear_combination (scalar b)^2*scalar t*(scalar r)^4*h

theorem normalized_correction (h : embed u = f - r₀ D * embed P) (c : ℝ) :
    embed (C c*u) = scalar c*f - r₀ D * embed (C c*P) := by
  rw [map_mul,map_mul,← scalar_eq,h];ring

theorem normalized_fractions {s : ℕ}
    (h : ∃ v : RPoly, v.natDegree ≤ s ∧
      f = embed v + partials D.z (fun i => D.ξ i * D.z i * P.eval (D.z i))) (c : ℝ) :
    ∃ v : RPoly, v.natDegree ≤ s ∧
      scalar c*f = embed v + partials D.z (fun i => D.ξ i * D.z i * (C c*P).eval (D.z i)) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨C c*v,(natDegree_C_mul_le _ _).trans hv,?_⟩
  rw [map_mul,← scalar_eq,mul_add,partials,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  simp only [eval_mul,eval_C,scalar_mul]
  ring

theorem ScalarData.correction_regular (h : ScalarData a D lam l w Z β) (c : ℝ) :
    inverseVar (scalar c * Z) / tRF ∈ atZero.ring := by
  rw [map_mul,inverse_scalar,mul_div_assoc]
  apply atZero.ring.mul_mem (atZero.real _)
  apply atZero_inverse (both_degree D lam) (both_ne D lam)
  rw [h.2.2.2,Nat.cast_mul,Nat.cast_ofNat]
  exact twoLists_grade _ _ _ _

end CriticalFeedback.Reflection
