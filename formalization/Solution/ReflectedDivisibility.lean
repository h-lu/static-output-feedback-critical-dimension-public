module

public import Solution.DegreeErrors

/-! # Reflection and elimination of two consecutive Chebyshev factors -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem hat_identity (j : ℕ) : hat (j+1)^2 - hat j * hat (j+2) = 1 := by
  simpa only [hat,sub_comp,pow_comp,mul_comp,one_comp] using
    congrArg (fun f : RPoly => f.comp (X^2+3)) (S_det j)

theorem hat_coprime {j : ℕ} (hj : 1 ≤ j) : IsCoprime (hat j) (hat (j-1)) := by
  obtain _|j := j
  · omega
  refine ⟨hat (j+1),-hat (j+2),?_⟩
  rw [Nat.add_sub_cancel]
  linear_combination hat_identity j

theorem reflectedDivisibility : ReflectedDivisibility := by
  intro j u w f g hj he
  have hr := congrArg negArg he
  simp only [negArg_mul,negArg_negArg,negArg_add,negArg_hat] at hr
  rw [mul_comm (negArg u) u] at hr
  have ha : u*negArg u ∣ reflectionDet f g * hat j := by
    refine ⟨w*negArg g-negArg w*g,?_⟩
    rw [reflectionDet,mul_sub,← mul_assoc,he,← mul_assoc _ (negArg w),hr]
    ring
  have hb : u*negArg u ∣ reflectionDet f g * hat (j-1) := by
    refine ⟨negArg w*f-w*negArg f,?_⟩
    rw [reflectionDet,mul_sub,← mul_assoc,hr,← mul_assoc _ w,he]
    ring
  obtain ⟨r,s,hrs⟩ := hat_coprime hj
  convert dvd_add (dvd_mul_of_dvd_left ha r) (dvd_mul_of_dvd_left hb s) using 1
  linear_combination -reflectionDet f g * hrs

end CriticalFeedback.Reflection
