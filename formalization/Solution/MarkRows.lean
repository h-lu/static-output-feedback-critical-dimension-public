module

public import Solution.NormalizeCofactor
public import Support.Quadrature

/-! # Grouping signed Hankel rows and strict lower corrections -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation

abbrev RowMark (n : ℕ) := Option (Option (Fin n))
abbrev Marks (n : ℕ) := Fin n → RowMark n

namespace Marks
variable {n : ℕ}

@[expose] def main (m : RowMark n) := if m = none then 1 else 0
@[expose] def unit (m : RowMark n) := if m = some none then 1 else 0
@[expose] def strict : RowMark n → ℕ
  | some (some _) => 1
  | _ => 0

@[expose] def order (a : Marks n) := ∑ i, main (a i)
@[expose] def extra (a : Marks n) := ∑ i, strict (a i)
@[expose] def rest (a : Marks n) := ∑ i, unit (a i)

theorem counts (a : Marks n) : order a + extra a + rest a = n := by
  rw [order,extra,rest,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := sum_congr rfl fun i _ => by
      rcases a i with _|(_|_) <;> simp [main,unit,strict]
    _ = n := by simp

theorem bound (a : Marks n) : order a + extra a ≤ n := by have := counts a;omega

@[expose] def entry (M : Mat RF n n) (i : Fin n) : RowMark n → Fin n → RF
  | none => fun j => M i j
  | some none => fun j => (1 : Mat RF n n) i j
  | some (some k) => fun j => subdiags n 0 i k * (1 : Mat RF n n) k j

@[expose] def table (M : Mat RF n n) (a : Marks n) : Mat RF n n :=
  Matrix.of fun i j => entry M i (a i) j

@[expose] def grouped (M : Mat RF n n) (j u : ℕ) :=
  ∑ a : Marks n, if order a = j ∧ extra a = u then (table M a).det else 0

variable {R : Type} [CommRing R]

@[expose] def weight (x y z : R) (m : RowMark n) := x^(main m) * y^(strict m) * z^(unit m)

theorem rows (M : Mat RF n n) (f : RF →+* R) (x y z : R) (i j : Fin n) :
    x * f (M i j) + y * f (subdiags n 0 i j) + z * (1 : Mat R n n) i j =
      ∑ m : RowMark n, weight x y z m * f (entry M i m j) := by
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [weight,main,unit,strict,entry,Option.some.injEq,reduceCtorEq,↓reduceIte,
    pow_zero,pow_one,mul_one,one_mul,Matrix.one_apply,apply_ite f,map_one,map_zero,
    mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ]
  ring

theorem regroup (M : Mat RF n n) (f : RF →+* R) (b : ℕ → ℕ → R) :
    (∑ a : Marks n, b (order a) (extra a) * f (table M a).det) =
      ∑ j ∈ range (n+1), ∑ u ∈ range (n+1-j), b j u * f (grouped M j u) := by
  simp only [grouped,map_sum,Finset.mul_sum]
  conv_rhs =>
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm (s := range (n+1))]
  apply sum_congr rfl
  intro a _
  have h := bound a
  rw [sum_eq_single_of_mem (order a) (mem_range.mpr (by omega)),
    sum_eq_single_of_mem (extra a) (mem_range.mpr (by omega))]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  intro j _ hj
  simp [Ne.symm hj]

theorem expand (M : Mat RF n n) (f : RF →+* R) (x y z : R) :
    (Matrix.of fun i j => x * f (M i j) + y * f (subdiags n 0 i j) +
      z * (1 : Mat R n n) i j).det =
      ∑ j ∈ range (n+1), ∑ u ∈ range (n+1-j),
        x^j * y^u * z^(n-j-u) * f (grouped M j u) := by
  simp_rw [rows M f x y z]
  rw [rows_sum,← regroup M f (fun j u => x^j * y^u * z^(n-j-u))]
  apply sum_congr rfl
  intro a _
  have he : rest a = n - order a - extra a := by have := counts a;omega
  rw [← he,← det_map_ring]
  refine (det_mul_column (fun i => weight x y z (a i)) ((table M a).map f)).trans ?_
  simp only [weight,prod_mul_distrib,prod_pow_eq_pow_sum,order,extra,rest]

end Marks
end CriticalFeedback.Dilation
