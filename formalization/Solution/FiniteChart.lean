module

public import Solution.FiniteCancellation

/-! # Finite divisibility with all multiplicities -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Reflection

theorem Res.cancel {x y : ℝ} {f g : RF} (h : Res x f y) (h' : Res x g (-y)) :
    Res x (f+g) 0 := by simpa only [add_neg_cancel] using h.add h'

theorem finiteChart : FiniteChart := by
  intro a J' D lam β l e c W₀ U w Z ha hd hl he hg _ _ hc hs
  let p := Dpoly a lam l.h l.k
  let f := embed c * w
  let P := c * p * dilate lam⁻¹ p
  have hp : p ≠ 0 := (he.DY_ne ha hl.1.ne).1
  obtain ⟨v,hv,hf⟩ := finite_scalar hd hg hc hs
  obtain ⟨u,hu⟩ := r₀_poly (P := P) hd ⟨v,hf⟩
  have heq : (fun j => w * embed (V lam l.P j)) = fun j => f * embed (U j) := by
    funext j
    rw [hc.2.2.2.2.2.1,map_mul]
    unfold f
    ring
  have hz := hs.2.2.2
  rw [heq] at hz
  have hv' : ∃ q, Z + finiteDiff lam f u W₀ p = embed q := by
    rw [hz]
    apply HasDen.remove hd hl.1
    · exact (HasDen.of_grade (twoLists_grade _ _ _ _)).add (diff_den hl.1.ne hp hu _)
    · intro i
      exact (res_first hd hl.1 _ _ i).cancel
        (first_residue hd hl.1 hp hu he.P_bound hc i)
    intro i
    exact (res_second hd hl.1 _ _ i).cancel
      (second_residue hd hl.1 hp hu he.P_bound hc i)
  exact ⟨⟨v,hv,hf⟩,u,hu,finite_dvd hl.1.ne hp (reduced_equation hl.1.ne hc hs) hv',
    (diff_expansions hl.1.ne hp hu).1,hv'⟩

end CriticalFeedback.Reflection
