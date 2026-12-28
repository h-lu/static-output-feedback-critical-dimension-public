module

public import Solution.RowLimits

/-! # The two insertion costs for high derivatives in the centered cases -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n a D k π j : ℕ} {A : Form n} {Y : Vec n}

theorem costs.test (hc : costs A a D k Y) (hπ : π ≤ 1) (j : ℕ) :
    let T := deriv (part π Y) j
    grade ((a:ℤ)+2*D-(2*(k:ℤ)+1)-2*↑(2*j+π:ℕ)-2)
      (Dilation.test A (sqV T) (sqV (deriv T 1))) := by
  have h1 (Z : Vec n) : scaleV (C 1) Z = Z := by funext i;simp [scaleV]
  simpa only [h1] using (hc π j 1 hπ).2

theorem test_odd (A : Form n) (Y Z : Vec n) :
    oddPart (test A (sqV Y) (sqV Z)) = test (mpart 1 A) Y Z := by
  simp only [test,insertV,applyV,vecMul,dotProduct,mpart,parity,one_ne_zero,ite_false,
    map_apply,sqV,Function.comp_apply,oddPart_sum,oddPart_mul,evenPart_sqSub,oddPart_sqSub,
    zero_mul,mul_zero,zero_add,add_zero]

namespace Centered
variable {d : Size} {q : ℝ} {x : Sample (layout d)}

theorem high_costs (hd : d.valid) (hc : d.centered) (hq : validQ q)
    (hx : sampleAt (layout d) q x) (hπ : π ≤ 1) (hj : ((layout d).g-1)/2 ≤ j) :
    let s := layout d
    let T := deriv (part π x.rows.G) j
    let Z := sqV (deriv T 1)
    grade (↑(d.L-2-d.e:ℕ)) (test (MJ s q x) (sqV T) Z) ∧
    grade (↑(d.L-1:ℕ)) (test (MW s q x) (sqV T) Z) := by
  have hs := valid hd
  have he := insertionCosts _ _ _ hs hq hx
  obtain ⟨m,hm⟩ := odd_g hd hc
  have h1 := hs.j₀.2
  have h2 := hs.w₀.2
  have h3 := L_grade hd
  have h4 := hd.g_eq
  have h5 := hd.dG_eq
  have h6 := hs.2.1
  have hf : (layout d).dF = d.a+d.b := rfl
  change (layout d).g+1 = (layout d).f+d.e at h4
  change d.L+(layout d).g = _ at h3
  change (layout d).dG = (layout d).g+d.b at h5
  change (layout d).dF = (layout d).f+d.b at hf
  exact ⟨(he.2.1.test hπ j).mono (by omega),(he.2.2.2.test hπ j).mono (by omega)⟩

theorem high_relation (hd : d.valid) (hc : d.centered) (hq : validQ q)
    (hx : sampleAt (layout d) q x) (hπ : π ≤ 1) (hj : ((layout d).g-1)/2 ≤ j) :
    let s := layout d
    let T := deriv (part π x.rows.G) j
    ∃ D H : RPoly, grade (↑(d.L-2-d.e:ℕ)) D ∧ grade (↑(d.L-1:ℕ)) H ∧
      test (divided q (covector s q x)) (sqV T) (sqV (deriv T 1)) = x.J*D+x.W*H := by
  have he := high_costs hd hc hq hx hπ hj
  exact ⟨_,_,he.1,he.2,by rw [hx.divided (valid hd) hq,test_add,test_scaleM,test_scaleM]⟩

theorem center_degree (hd : d.valid) (hc : d.centered) :
    (E₀ d).Monic ∧ (E₀ d).natDegree = ell d ∧ (sqSub (V₀ d)) ≠ 0 ∧
      (X^d.e*sqSub (E₀ d)).natDegree = d.L ∧ X^d.e*sqSub (E₀ d) ≠ 0 := by
  obtain ⟨hm,he⟩ : (E₀ d).Monic ∧ (E₀ d).natDegree = ell d := by
    rw [E₀_eq,← (parity_ell hd hc).2]
    exact reverseP_monic _
  have ha : sqSub (E₀ d) ≠ 0 := mt sqSub_eq_zero.mp hm.ne_zero
  refine ⟨hm,he,?_,?_,mul_ne_zero (pow_ne_zero _ X_ne_zero) ha⟩
  · rw [V₀_eq,← reflect_P]
    exact mt reflect_eq_zero_iff.mp (P_shape _).1.ne_zero
  rw [natDegree_X_pow_mul _ ha,sqSub_degree,he]
  have := (parity_ell hd hc).1
  omega

end Centered
end CriticalFeedback.Dilation
