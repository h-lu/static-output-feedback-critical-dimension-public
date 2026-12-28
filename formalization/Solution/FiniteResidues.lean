module

public import Solution.PolynomialMinors

/-! # Exact residue formulas on the constant-determinant locus -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a J : ℕ} {D : Nodes J} {lam s c : ℝ}

theorem correction_first (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0)
    (hs : (system a D lam s).det ≠ 0) (Y : Three a) (i : Fin J) :
    Res (D.z i) (correctionZ a lam (rowsOn a D lam s Y))
      (-s*D.ξ i * dot (rowValue (normal (rowsOn a D lam s Y)) (lam*D.z i))
        (Trows a D lam s Y i) / D.z i) := by
  have he := combined_first hd hl hs Y i (Q a) (-E a)
  dsimp only at he
  rwa [← correction_eq,AB_eval ha,one_mul] at he

theorem correction_second (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0) (s : ℝ)
    (Y : Three a) (i : Fin J) :
    Res (D.z i / lam) (correctionZ a lam (rowsOn a D lam s Y))
      (-s*D.ξ i * dot (rowValue (normal (rowsOn a D lam s Y)) (D.z i / lam))
        (Lrows a D lam s Y i) / D.z i) := by
  have he := combined_second hd hl s Y i (Q a) (-E a)
  dsimp only at he
  rwa [← correction_eq,AB_eval ha,one_mul] at he

theorem finiteResidues : FiniteResidues := by
  intro a J D lam s c Y ha hd hl hs he
  have hg := correction_grade ha hd hl he
  rw [determinant_eq hl.ne] at he
  obtain ⟨h₀,h₁⟩ := correction_response ha he
  refine ⟨h₀,h₁,fun j => ?_,?_,fun j => ?_⟩
  · exact partials_decomp hd.2.1 (normal_clear ha hd lam s Y j) (fun i => normal_res hd lam s Y i j)
  · exact twoLists_unique hd hl hg (correction_first ha hd hl hs Y) (correction_second ha hd hl s Y)
  rw [normal_response _ _ hl.ne,h₀,h₁]
  ring

end CriticalFeedback.Reflection
