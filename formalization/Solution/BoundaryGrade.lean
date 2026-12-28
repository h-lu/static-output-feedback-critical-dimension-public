module

public import Solution.GaussWeights

/-! # Strict grade loss outside the unmarked boundary term -/

public section
noncomputable section
open Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {j u n : ℕ} {d : Size} {l : Block} {q c : ℝ} {G : Graph} {p : RPoly}

theorem φ_top (hq : q ≠ 0) (c : ℝ) {n : ℕ} (h : p.natDegree ≤ n) :
    (p.comp (φ q c 1)).coeff n = p.coeff n * q^n := by
  have he : (φ q c 1).coeff 1 = q := by simp [φ,coeff_C_mul]
  have hd : (φ q c 1).natDegree = 1 := (φ_degree _ _ _).antisymm
    (le_natDegree_of_ne_zero (he.trans_ne hq))
  rcases h.eq_or_lt with rfl|h
  · have ht := coeff_comp_degree_mul_degree (p := p) (q := φ q c 1) (by omega)
    rw [leadingCoeff,leadingCoeff,hd,he,mul_one] at ht
    exact ht
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,hd,mul_one];exact h :
    (p.comp (φ q c 1)).natDegree < n),coeff_eq_zero_of_natDegree_lt h,zero_mul]

theorem sc_scale (a : ℝ) (f : RPoly) : sc (C a * f) = a * sc f :=
  by rw [C_mul'];exact map_smul scMap a f

theorem sc_sum {ι : Type} (s : Finset ι) (f : ι → RPoly) :
    sc (∑ i ∈ s, f i) = ∑ i ∈ s, sc (f i) := map_sum scMap f s

theorem sc_zero : sc 0 = 0 := map_zero scMap

theorem boundary_loss (hd : d.valid) (h : l.i ≠ d.a ∨ j+u ≠ 0) :
    termBound d l j u < (↑(d.L+l.i+j+u-d.a : ℕ) : ℤ) := by
  let x := (l.i:ℤ) + j - d.a
  have := hd.a_lt_L
  have he : (↑(d.L+l.i+j+u-d.a : ℕ) : ℤ) = d.L+x+u := by unfold x;omega
  rw [he,termBound,gradeBound]
  by_cases hx : x = 0
  · have hu : 0 < (j:ℤ)+u := by unfold x at hx;omega
    rw [show (l.i:ℤ) + j - d.a = 0 from hx,hx]
    linarith
  have ht := strict_loss hd hx
  unfold x at *
  linarith

theorem boundary_vanish (hd : d.valid) (h : l.i ≠ d.a ∨ j+u ≠ 0)
    (hp : grade (termBound d l j u) p) :
    sc (P (d.L+l.i+j+u-d.a) * p) = 0 := by
  rcases hp with rfl|hp
  · rw [mul_zero,sc_zero]
  have ht := Int.ofNat_lt.mp (hp.trans_lt (boundary_loss hd h))
  rw [sc_top ht.le,coeff_eq_zero_of_natDegree_lt ht,mul_zero]

theorem boundary_grade (hi : l.i = d.a) (hp : grade (termBound d l j u) p) :
    grade (2*(d.L:ℤ) + d.e*j - 2*(j:ℤ)^2) (P (d.L+l.i+j+u-d.a) * p) := by
  have ht : grade (↑(d.L+l.i+j+u-d.a : ℕ) : ℤ) (P (d.L+l.i+j+u-d.a)) :=
    grade_nat.mpr (P_degree _).le
  refine (ht.mul hp).mono ?_
  have he : (↑(d.L+l.i+j+u-d.a : ℕ) : ℤ) = d.L+(j:ℤ)+u := by omega
  rw [he,termBound,gradeBound,hi]
  linarith

theorem boundary_bound (hd : d.valid) (hi : l.i = d.a) (hp : grade (termBound d l j u) p) :
    (P (d.L+l.i+j+u-d.a) * p).natDegree ≤ 2*d.L := by
  apply grade_nat.mp
  refine (boundary_grade hi hp).mono ?_
  push_cast
  by_cases hj : j = 0
  · simp [hj]
  linarith [strict_loss hd (x := (j:ℤ)) (by omega)]

theorem boundary_lower (hd : d.valid) (hi : l.i = d.a) (hj : j ≠ 0)
    (hp : grade (termBound d l j u) p) :
    (P (d.L+l.i+j+u-d.a) * p).coeff (2*d.L) = 0 := by
  rcases boundary_grade hi hp with h|h
  · rw [h,coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  apply Int.ofNat_lt.mp
  push_cast
  linarith [strict_loss hd (x := (j:ℤ)) (by omega)]

end CriticalFeedback.Dilation
