module

public import Solution.BivariateFactors

/-! # The last coefficient row and the evaluation of the residual factor -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation

theorem grade.shift {h : ℤ} {f : RPoly} (hf : grade h f) (k : ℕ) :
    grade (h+k) (X^k*f) := by
  rw [add_comm]
  exact grade.mul (Or.inr (by rw [natDegree_X_pow])) hf

namespace Centered
variable {d : Size} {q : ℝ} {s : Lists} {x : Sample s}

theorem h_ge_g (hs : s.valid) : s.g ≤ s.h := by
  have hn : 1 ≤ s.dG+1-s.g := by have := hs.2.2.2;omega
  exact (show s.g ≤ s.g*(s.dG+1-s.g) by simpa using Nat.mul_le_mul_left s.g hn).trans
    (Nat.le_add_left _ _)

theorem dG_eq (hd : d.valid) : (layout d).dG = (layout d).g + d.b := hd.dG_eq

theorem ellGrade (hd : d.valid) : d.L = (layout d).h-(layout d).g+d.b := by
  have he := L_grade hd
  have := h_ge_g (valid hd)
  change (layout d).g ≤ (layout d).h at this
  change d.L+(layout d).g = _ at he
  omega

theorem factor_exists (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x)
    {b : ℕ} (hb : s.dG = s.g + b) :
    ∃ Ξ : Polynomial RPoly,
      phi2 (covector s q x) x.rows.G = factors s.g q * Ξ ∧ Ξ.natDegree ≤ b ∧
        (∀ j, grade (s.h-s.g : ℕ) (Ξ.coeff j)) ∧
        Ξ.eval (C (q^s.g)*X) = C (μ s q x) * x.W := by
  have hz (j : ℕ) (hj : j < s.g) :
      (phi2 (covector s q x) x.rows.G).eval (C (q^j)*X) = 0 := by
    rw [phi_dilate,hx.G j hj]
  obtain ⟨Ξ,he⟩ := factors_dvd hq hz
  refine ⟨Ξ,he,factors_quot_grade he (hb ▸ phi_degree _ hx.1.2.1),?_,?_⟩
  · intro j
    rw [Nat.cast_sub (h_ge_g hs)]
    exact factors_grade hq (A := Ξ) (g := s.g) (fun j => by
      rw [← he];exact phi_grade (hx.Ugrade hs) _ _) _
  · have ht := hx.W
    rw [← phi_dilate,he,eval_mul,factors_eval] at ht
    have hn := factors_ne hq s.g
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero s.g X_ne_zero))
    rw [ht,μ,mul_left_comm _ (C (x.β/_)),← mul_assoc,← mul_assoc,← map_mul,
      div_mul_cancel₀ _ hn]

theorem phi_high {U G : Vec s.n} {b : ℕ} (hb : s.dG = s.g+b)
    {Ξ : Polynomial RPoly} (he : phi2 U G = factors s.g q * Ξ)
    (hh : Ξ.natDegree ≤ b) :
    applyV U (constV (vCoeff G s.dG)) = Ξ.coeff b := by
  have hm := (factors_monic s.g q).coeff_natDegree
  rw [factors_degree] at hm
  rw [← phi_coeff,he,hb,coeff_mul_add_eq_of_natDegree_le (factors_degree _ _).le hh,
    hm,one_mul]

variable {y : Sample (layout d)}

theorem factor_with_high (hd : d.valid) (hq : validQ q) (hx : sampleAt (layout d) q y) :
    let s := layout d
    ∃ Ξ : Polynomial RPoly,
      phi2 (covector s q y) y.rows.G = factors s.g q * Ξ ∧ Ξ.natDegree ≤ d.b ∧
        (∀ j, grade (s.h-s.g : ℕ) (Ξ.coeff j)) ∧
        Ξ.eval (C (q^s.g)*X) = C (μ s q y) * y.W ∧
        grade (d.L-1 : ℕ) (highRow d q y) ∧
        (highRow d q y).coeff (d.L-1) = (Ξ.coeff d.b).coeff (s.h-s.g) := by
  obtain ⟨Ξ,he,hh,ha,hμ⟩ := factor_exists (valid hd) hq hx (dG_eq hd)
  refine ⟨Ξ,he,hh,ha,hμ,?_⟩
  have ht := phi_high (dG_eq hd) he hh
  have hl : d.L-1 = ((layout d).h-(layout d).g)+(d.b-1) := by
    have := hd.2.1
    rw [ellGrade hd];omega
  simp only [highRow,ht,hl,coeff_X_pow_mul,Nat.cast_add,and_true]
  exact (ha _).shift _

theorem eval_high {A : Polynomial RPoly} {h b : ℕ} (ha : A.natDegree ≤ b)
    (hc : ∀ j, grade h (A.coeff j)) (t : ℝ) :
    (A.eval (C t*X)).coeff (h+b) = t^b*(A.coeff b).coeff h := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ha),finsetSum_coeff,
    sum_eq_single_of_mem b (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [mul_pow,← map_pow,mul_comm (A.coeff _),mul_assoc,coeff_C_mul,coeff_X_pow_mul]
  intro j hj he
  have ht : grade (↑(h+j:ℕ)) (A.coeff j * (C t*X)^j) := by
    rw [Nat.cast_add,mul_pow,← map_pow,mul_comm,mul_assoc]
    exact ((hc j).shift _).scale _
  rw [mem_range] at hj
  exact coeff_eq_zero_of_natDegree_lt ((grade_nat.mp ht).trans_lt (by omega))

theorem mu_high (hd : d.valid) (hq : validQ q) (hx : sampleAt (layout d) q y) :
    μ (layout d) q y * y.W.coeff d.L =
      q^((layout d).g*d.b) * (highRow d q y).coeff (d.L-1) := by
  obtain ⟨Ξ,_,hh,ha,hμ,_,ht⟩ := factor_with_high hd hq hx
  have he := eval_high hh ha (q^(layout d).g)
  rw [hμ,coeff_C_mul,← ellGrade hd,← pow_mul,← ht] at he
  exact he

end Centered
end CriticalFeedback.Dilation
