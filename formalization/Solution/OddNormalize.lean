module

public import Solution.OddNorm

/-! # Joint normalization of the odd case and its lowered row -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

variable {j : ℕ}

@[expose] def oddF (m F Z : ℝ) : RPoly := C F - C (m*Z)*X
@[expose] def oddY (j : ℕ) (m F Z : ℝ) := oddF m F Z*hat j + hat (j+1)
@[expose] def oddZ (j : ℕ) (m F Z : ℝ) := oddF m F Z*hat (j-1) + hat j

theorem odd_ratio {m u w q h y z : ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hq : q ≠ 0) (ht : -u^2*w = m*q*h) (hz : z = y*h*w/(u*w)^2) : y/q = -(m*z) := by
  rw [hz]
  field_simp
  linear_combination -y * ht

theorem FiniteData.ok.odd_normal (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Odd e.ℓ) (hd : l.δ a e = 3) (hj : 2*j = e.p₀ a+1) :
    ∃ c F Z : ℝ, c ≠ 0 ∧ C c*l.Y a = oddY j (μ a) F Z ∧ C c*l.Z a = oddZ j (μ a) F Z ∧
      Z = meetSq (l.u*l.core.w)/(l.u.leadingCoeff*l.core.w.leadingCoeff)^2 ∧
      Astar (j-1) ≤ Z ∧ 5/2 < Z := by
  obtain ⟨x,y,q,hy,hz,_,hq⟩ := hl.odd_pair ha hg he hj
  have hq' := hq hd
  have hn : q ≠ 0 := hq'.trans_ne (leadingCoeff_ne_zero.mpr (hl.Y_ne ha hg))
  let z := meetSq (l.u*l.core.w)/(l.u.leadingCoeff*l.core.w.leadingCoeff)^2
  have ht := hl.top_equation ha hg (by omega)
  rw [← hq'] at ht
  have hr : y/q = -(μ a*z) := odd_ratio (leadingCoeff_ne_zero.mpr hl.u_ne)
    (leadingCoeff_ne_zero.mpr hl.w_ne) hn ht (by unfold z;rw [hl.odd_norm ha hg hd hj hz])
  have hf : C q⁻¹*affine x y = oddF (μ a) (x/q) z := by
    rw [affine,mul_add,← mul_assoc,← map_mul,← map_mul,← div_eq_inv_mul,← div_eq_inv_mul,
      hr,map_neg,neg_mul,← sub_eq_add_neg,oddF]
  have hm := hl.odd_min ha hg (by omega) hj
  refine ⟨q⁻¹,x/q,z,inv_ne_zero hn,?_,?_,rfl,hm,
    ((astar_bounds (j-1)).1.trans (astar_bounds (j-1)).2).trans_le hm⟩
  · rw [hy,mul_add,← mul_assoc,hf,← mul_assoc (C _),← map_mul,inv_mul_cancel₀ hn,
      map_one,one_mul,oddY]
  rw [hz,mul_add,← mul_assoc,hf,← mul_assoc (C _),← map_mul,inv_mul_cancel₀ hn,
    map_one,one_mul,oddZ]

end CriticalFeedback.Reflection
