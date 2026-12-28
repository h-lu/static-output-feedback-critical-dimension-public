module

public import Solution.TrackProduct

/-! # The last column of the alternant and the endpoint with no odd coefficients -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem alternantTest : AlternantTest := by
  intro a e α H hn hh hd
  rintro ⟨b,hb⟩
  let A := Matrix.of fun i (j : Fin (e.ℓ+1)) =>
    if j.val = e.ℓ then (α i)^(2*r a) else (α i)^(2*j.val)
  let c : Fin (e.ℓ+1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) H b
  have hm : A.mulVec c = 0 := by
    funext i
    apply mul_right_cancel₀ (hn i)
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,add_mul,sum_mul]
    simp only [A,Matrix.of_apply,Fin.val_last,Fin.val_castSucc,c,Fin.lastCases_last,
      Fin.lastCases_castSucc,ite_true,Pi.zero_apply,zero_mul]
    have he : (∑ k : Fin e.ℓ, (if k.val = e.ℓ then (α i)^(2*r a) else
        (α i)^(2*k.val)) * b k * α i) = -H * (α i)^(2*r a+1) := by
      refine Eq.trans ?_ (hb i)
      refine sum_congr rfl fun k _ => ?_
      rw [ite_eq_right k.isLt.ne,pow_succ,mul_comm _ (b k),mul_assoc]
    rw [he,pow_succ]
    ring
  have hz := congrFun (Matrix.eq_zero_of_mulVec_eq_zero (show A.det ≠ 0 from hd) hm)
    (Fin.last e.ℓ)
  unfold c at hz
  rw [Fin.lastCases_last,Pi.zero_apply] at hz
  exact Complex.ofReal_ne_zero.mpr hh hz

end CriticalFeedback.Reflection
