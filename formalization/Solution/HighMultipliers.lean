module

public import Solution.PrescribedRow

/-! # Two multipliers from the last coefficient row -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {n k l a K f b r d : ℕ} {H : Generators n} {q z : ℝ}

theorem high_multiplier (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV K H.G)
    (hle : f ≤ b+k) (hs : spanGrade a K (k+1) (l+1) = r)
    (he : d + (ν k l + f + K) = r+b) :
    ∃ D : RPoly, X^f * D = X^b * test (delForm k l q H z) H.F (constV (vCoeff H.G K)) ∧
      grade d D ∧ D.coeff d = z * (delMat k l q H H.F (coeffRow H.G K)).det.coeff r := by
  let Z := constV (vCoeff H.G K)
  let T := test (delForm k l q H z) H.F Z
  obtain ⟨hd,ht⟩ := delForm.high_input (z := z) (q := q) hn hf hg le_rfl
  have hv : X^f ∣ X^b*T := by
    apply (pow_dvd_pow _ hle).trans
    rw [pow_add]
    exact mul_dvd_mul_left _ hd
  obtain ⟨D,hD⟩ := hv
  refine ⟨D,hD.symm,?_,?_⟩
  · rw [hs] at ht
    refine (grade.strip (k := f) (t := (r:ℤ)-K-ν k l+b) ?_).mono (by omega)
    rw [← hD]
    exact ht.shift _
  have heq : X^(ν k l + f + K)*D =
      X^b * (C z * (delMat k l q H H.F (coeffRow H.G K)).det) := by
    have htest : X^(ν k l) * T = C z * (delMat k l q H H.F Z).det :=
      delForm.test_eq H.F Z hn hf hg
    rw [coeffRow,del_scale hn,pow_add,pow_add]
    change _ = X^b * (C z * (X^K * (delMat k l q H H.F Z).det))
    linear_combination -(X^(ν k l)*X^K)*hD + (X^b*X^K)*htest
  rw [← coeff_X_pow_mul D (ν k l+f+K) d,heq,he,coeff_X_pow_mul,coeff_C_mul]

namespace Centered
variable {s : Lists} {x : Sample s}

theorem high_identity (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    (hb : 0 < b) {D H : RPoly} {Z : Vec s.n}
    (hD : X^s.f*D = X^b*test (MJ s q x) x.rows.F Z)
    (hH : X^s.f*H = X^b*test (MW s q x) x.rows.F Z) :
    -(monicBack s q x * (X^(b-1)*applyV (covector s q x) Z)) =
      x.J*(C (ρ s q x)⁻¹*D) + x.W*(C (ρ s q x)⁻¹*H) := by
  have he := hx.test hs hq x.rows.F Z
  dsimp only at he
  rw [hx.Fzero hs,zero_mul,zero_sub,← (backward_grade hs hq hx).1] at he
  apply mul_left_cancel₀ (pow_ne_zero s.f (X_ne_zero (R := ℝ)))
  rw [show X^b = (X:RPoly)^(b-1)*X by rw [← pow_succ,Nat.sub_add_cancel hb]] at hD hH
  unfold monicBack
  linear_combination (C (ρ s q x)⁻¹*X^(b-1))*he - (C (ρ s q x)⁻¹*x.J)*hD -
    (C (ρ s q x)⁻¹*x.W)*hH

end Centered
end CriticalFeedback.Dilation
