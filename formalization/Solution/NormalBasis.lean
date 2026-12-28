module

public import Solution.PairLimits

/-! # Transport of the normal by an arbitrary real change of the three columns -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {T L₀ : Mat ℝ 3 3} {f g U : Row} {lam κ : ℝ}

theorem right_column {n : ℕ} (Y : Mat ℝ (n+1) 3) (T : Mat ℝ 3 3) :
    column (Y*T) = rightRow T (column Y) := by
  funext j
  rw [column_mul _ _ _ (by omega)]
  simp [rightRow,vecMul,dotProduct,mul_comm]

theorem F_right (ha : 1 ≤ a) (Y : Three a) (T : Mat ℝ 3 3) :
    F a (Y*T) = rightRow T (F a Y) := by
  have he : blockF ha (Y*T) = blockF ha Y * T := rfl
  rw [funext (F_eq ha _),he,right_column,funext (F_eq ha _)]

theorem G_right (ha : 1 ≤ a) (Y : Three a) (T : Mat ℝ 3 3) :
    G a (Y*T) = rightRow T (G a Y) := by
  have he : blockG ha (Y*T) = blockG ha Y * T := rfl
  rw [funext (G_eq ha _),he,right_column,funext (G_eq ha _)]

theorem move_right (lam : ℝ) (T : Mat ℝ 3 3) (U : Row) :
    moveRow lam (rightRow T U) = rightRow T (moveRow lam U) := by
  simpa only [step,pow_one,dil,moveRow] using step_rightRow T lam U 1

theorem right_twice (ht : L₀*T = 1) (U : Row) : rightRow T (rightRow L₀ U) = U := by
  rw [rightRow,rightRow,vecMul_vecMul,← Matrix.map_mul,ht,
    Matrix.map_one _ (map_zero _) (map_one _),vecMul_one]

theorem right_dot (T : Mat ℝ 3 3) (U V : Row) :
    dot U (rightRow T V) = dot (rightRow Tᵀ U) V := by
  change U ⬝ᵥ (V ᵥ* T.map C) = (U ᵥ* (T.map C)ᵀ) ⬝ᵥ V
  rw [← mulVec_transpose,dotProduct_mulVec]

theorem dot_cancel (ht : L₀*Tᵀ = 1) (U V : Row) :
    dot (rightRow L₀ U) (rightRow T V) = dot U V := by
  rw [right_dot,right_twice ht]

theorem det_right (T : Mat ℝ 3 3) (U V W : Row) :
    dot (rightRow T W) (cross (rightRow T U) (rightRow T V)) =
      dot W (cross U V) * C T.det := by
  have he : Matrix.of ![rightRow T W,rightRow T U,rightRow T V] =
      Matrix.of ![W,U,V] * T.map C := by
    ext i j : 1
    fin_cases i <;> rfl
  rw [dot_cross_matrix,he,det_mul,dot_cross_matrix,det_map_ring]

theorem cross_right (ht : Tᵀ*L₀ = 1) (U V : Row) :
    cross (rightRow L₀ U) (rightRow L₀ V) = scaleV (C L₀.det) (rightRow T (cross U V)) := by
  funext j
  have he := det_right L₀ U V (rightRow Tᵀ (unitV j))
  rw [right_twice ht,← right_dot,dot_symm,dot_symm (unitV j)] at he
  change applyV _ (unitV j) = applyV _ (unitV j) * _ at he
  rw [applyV_unitV,applyV_unitV,mul_comm] at he
  exact he

theorem rhs_right (a : ℕ) (lam : ℝ) (T : Mat ℝ 3 3) (f g : Row) :
    normalRhs a lam (rightRow T f) (rightRow T g) = rightRow T (normalRhs a lam f g) := by
  funext j
  change Q a * moveRow lam (rightRow T f) j - E a * moveRow lam (rightRow T g) j = _
  rw [move_right,move_right]
  simp only [rightRow,normalRhs,moveRow,Function.comp_apply,vecMul,dotProduct,mul_sum,
    sub_mul,← sum_sub_distrib,mul_assoc]

theorem normal_right (h : NormalEquation a lam f g U κ) (h₁ : L₀*Tᵀ = 1) (h₂ : Tᵀ*L₀ = 1) :
    NormalEquation a lam (rightRow T f) (rightRow T g) (rightRow L₀ U) (L₀.det*κ) := by
  refine ⟨(dot_cancel h₁ _ _).trans h.1,(dot_cancel h₁ _ _).trans h.2.1,fun j => ?_⟩
  rw [move_right,cross_right h₂,rhs_right]
  simp only [scaleV,rightRow,vecMul,dotProduct,h.2.2,map_mul,mul_assoc,← mul_sum]
  ring

theorem normal_scale (h : NormalEquation a lam f g U κ) (c : ℝ) :
    NormalEquation a lam f g (scaleV (C c) U) (c^2 * κ) := by
  have hd (v : Row) (he : dot U v = 0) : dot (scaleV (C c) U) v = 0 :=
    (scaleV_applyV U v (C c)).trans (by rw [show applyV U v = 0 from he,mul_zero])
  refine ⟨hd _ h.1,hd _ h.2.1,fun j => ?_⟩
  have hm : moveRow lam (scaleV (C c) U) = scaleV (C c) (moveRow lam U) := by
    funext k
    change dilHom lam (C c * U k) = C c * dilHom lam (U k)
    rw [map_mul,dilHom_C]
  rw [hm,map_mul,map_pow,mul_assoc X,mul_assoc (C c ^ 2),mul_left_comm X,← mul_assoc X,← h.2.2]
  fin_cases j <;> simp [cross,scaleV] <;> ring

end CriticalFeedback.Reflection
