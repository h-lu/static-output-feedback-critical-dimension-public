module

public import Solution.ReflectionBezout
public import Solution.DisplacementBound

/-! # Cross products over commutative rings and their grade bounds -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation

section
variable {R T : Type} [CommRing R] [CommRing T]
variable (u v w z : Fin 3 → R)

theorem dot_three : dot u v = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [dot,Fin.sum_univ_succ,add_assoc]

theorem dot_symm : dot u v = dot v u := dotProduct_comm _ _

theorem cross_dot_l : dot (cross u v) u = 0 := by
  simp [dot_three,cross];ring

theorem cross_dot_r : dot (cross u v) v = 0 := by
  simp [dot_three,cross];ring

theorem dot_cross : dot u (cross v w) = dot (cross u v) w := by
  simp [dot_three,cross];ring

theorem cross_self : cross u u = 0 := by
  funext j;fin_cases j <;> simp [cross,mul_comm]

theorem cross_swap : cross u v = - cross v u := by
  funext j;fin_cases j <;> simp [cross,mul_comm]

theorem cross_triple (j : Fin 3) :
    cross u (cross v w) j = dot u w * v j - dot u v * w j := by
  fin_cases j <;> simp [dot_three,cross] <;> ring

theorem cross_pair :
    dot (cross u v) (cross w z) = dot u w * dot v z - dot v w * dot u z := by
  simp [dot_three,cross];ring

theorem cross_entry {i j : Fin 3} (h : cross u v = 0) : u i * v j = v i * u j := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [cross,sub_eq_zero] at h₀ h₁ h₂
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
    first | exact mul_comm .. | solve_by_elim [Eq.symm,Eq.trans,mul_comm]

theorem map_cross (φ : R →+* T) : φ ∘ cross u v = cross (φ ∘ u) (φ ∘ v) := by
  funext j;fin_cases j <;> simp [cross]

theorem map_dot (φ : R →+* T) : φ (dot u v) = dot (φ ∘ u) (φ ∘ v) := by
  simp only [dot,Function.comp_apply,map_sum,map_mul]

theorem dot_cross_matrix :
    dot u (cross v w) = Matrix.det (Matrix.of ![u,v,w]) := by
  simp [dot_three,cross,Matrix.det_fin_three];ring

end

variable {i j : ℤ} {f g : Row}

theorem cross_grade (hf : gradeV i f) (hg : gradeV j g) :
    gradeV (i+j) (cross f g) := by
  intro k
  fin_cases k <;> simp only [cross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
    exact ((hf _).mul (hg _)).sub ((hf _).mul (hg _))

theorem cross_eq_wedge (f g : Row) :
    cross f g = ![wedge f g 1 2,wedge f g 2 0,wedge f g 0 1] := by
  simp [wedge,cross,mul_comm]

theorem cross_move (lam : ℝ) (f g : Row) :
    moveRow lam (cross f g) = cross (moveRow lam f) (moveRow lam g) :=
  map_cross f g (dilHom lam)

theorem move_grade (h : gradeV i f) (lam : ℝ) : gradeV i (moveRow lam f) :=
  fun k => (h k).dilHom lam

theorem move_inj {lam : ℝ} (hl : lam ≠ 0) : Function.Injective (moveRow lam) :=
  Function.LeftInverse.injective (g := moveRow lam⁻¹) fun f => funext fun j => dilHom_inv hl (f j)

end CriticalFeedback.Reflection
