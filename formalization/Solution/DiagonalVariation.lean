module

public import Solution.DiagonalIntegral
public import Solution.PencilData

/-! # A derivation varying only the diagonal of a nilpotent matrix vanishes there -/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback.Pencil

@[expose] def constants (D : Diff) : Subfield ℂ where
  carrier := {x | D x = 0}
  mul_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    show D (a*b) = 0
    rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    show D (a+b) = 0
    rw [map_add,ha,hb,add_zero]
  zero_mem' := map_zero D
  neg_mem' := by
    intro a ha
    change D a = 0 at ha
    show D (-a) = 0
    rw [map_neg,ha,neg_zero]
  inv_mem' := by
    intro a ha
    change D a = 0 at ha
    show D a⁻¹ = 0
    rw [D.leibniz_inv,ha,smul_zero]

theorem diff_aeval (D : Diff) (x : ℂ) (f : Polynomial (constants D)) :
    D (aeval x f) = aeval x (derivative f) * D x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n a =>
    have ha : D (algebraMap (constants D) ℂ a) = 0 := a.property
    rw [aeval_monomial,derivative_monomial,aeval_monomial,D.leibniz,ha,smul_zero,
      add_zero,D.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
    ring

theorem diff_integral {D : Diff} {x : ℂ} (hx : IsIntegral (constants D) x) : D x = 0 := by
  have h := diff_aeval D x (minpoly (constants D) x)
  rw [minpoly.aeval,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nilpotent_variation {M : L ι ι} {D : Diff} {v : Space ι}
    (hn : IsNilpotent M) (hd : variation M D = (Matrix.diagonal v).toLin') : v = 0 := by
  let A := LinearMap.toMatrix' M
  have ht : A.toLin' = M := Matrix.toLin'_toMatrix' M
  have he : A.map D = Matrix.diagonal v := by
    apply Matrix.toLin'.injective
    rw [← variation_matrix,ht,hd]
  obtain ⟨n,h⟩ : IsNilpotent A := hn.map LinearMap.toMatrixAlgEquiv'
  have ho (i j : ι) (hij : i ≠ j) : A i j ∈ constants D := by
    change A.map D i j = 0
    rw [he,diagonal_apply_ne _ hij]
  funext i
  have hu : A^(n+1) = 0 := by rw [pow_succ,h,zero_mul]
  have hi : A.map D i i = 0 := diff_integral (integral_diagonal (constants D) ho hu i)
  rwa [he,diagonal_apply_eq] at hi

end CriticalFeedback.Pencil

