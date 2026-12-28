module

public import Solution.NormalExclusion
public import Support.Scalar

/-! # Independence of three successive dilations -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {P U : Row} {lam : ℝ}

theorem triple_iff : Triple (P 0) (P 1) (P 2) ↔
    ∀ v : Fin 3 → ℝ, dot P (constV v) = 0 → v = 0 := by
  constructor
  · intro h v hv
    rw [dot_symm,dot_three] at hv
    obtain ⟨h₀,h₁,h₂⟩ := h _ _ _ hv
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  intro h x y z he
  have ht := h ![x,y,z] (by rw [dot_symm,dot_three];exact he)
  exact ⟨congrFun ht 0,congrFun ht 1,congrFun ht 2⟩

theorem triple_entry (hp : Triple (P 0) (P 1) (P 2)) (j : Fin 3) : P j ≠ 0 := by
  intro hj
  have h := triple_iff.mp hp (Pi.single j 1) (by simp [constV,dot,Pi.single_apply,hj])
  exact one_ne_zero (by simpa using congrFun h j : (1:ℝ) = 0)

theorem triple_ne (hp : Triple (P 0) (P 1) (P 2)) : P ≠ 0 :=
  fun h => triple_entry hp 0 (congrFun h 0)

theorem move_mul (t s : ℝ) (P : Row) :
    moveRow t (moveRow s P) = moveRow (s*t) P := funext fun j => dilHom_mul t s (P j)

theorem move_zero (t : ℝ) : moveRow t 0 = 0 := funext fun _ => map_zero (dilHom t)

theorem move_ne (hl : lam ≠ 0) (hp : P ≠ 0) : moveRow lam P ≠ 0 :=
  fun h => hp (move_inj hl (h.trans (move_zero _).symm))

theorem dilation_kills (hl : validQ lam) (hp : Triple (P 0) (P 1) (P 2))
    (hk : ∀ i, dot U (moveRow (lam^i) P) = 0) : U = 0 := by
  have hi : Function.Injective (fun i : ℕ => C (lam^i)*X) :=
    fun _ _ he => hl.powers (C_injective (mul_right_cancel₀ X_ne_zero he))
  have he : Centered.phi2 U P = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨i,rfl⟩
    change (Centered.phi2 U P).eval (C (lam^i)*X) = 0
    rw [Centered.phi_dilate]
    exact hk i
  have ht (i : ℕ) : dot U (constV (vCoeff P i)) = 0 := by
    rw [show dot _ _ = applyV U (constV (vCoeff P i)) from rfl,
      ← Centered.phi_coeff,he,coeff_zero]
  funext j
  ext i
  exact (show (U j).coeff i = 0 from congrFun (triple_iff.mp hp _ (perpendicular_coeff ht i)) j).trans
    (coeff_zero i).symm

theorem move_self (P : Row) : moveRow 1 P = P := funext fun j => dilHom_one (P j)

theorem move_perp (t : ℝ) (he : dot U P = 0) : dot (moveRow t U) (moveRow t P) = 0 :=
  (map_dot U P (dilHom t)).symm.trans (by rw [he,map_zero])

theorem cross_move_ne (hl : validQ lam) (hp : Triple (P 0) (P 1) (P 2)) :
    cross P (moveRow lam P) ≠ 0 := by
  intro h
  let U : Row := ![P 1,-P 0,0]
  have ht : U = 0 := by
    apply dilation_kills hl hp
    intro i
    induction i with
    | zero => rw [pow_zero,move_self];simp [U,dot_three,mul_comm]
    | succ i ih =>
      have he : cross (moveRow (lam^i) P) (moveRow (lam^(i+1)) P) = 0 := by
        rw [pow_succ',← move_mul,← cross_move,h,move_zero]
      rw [dot_symm]
      exact perp_of_cross he ((dot_symm _ _).trans ih)
        (move_ne (pow_ne_zero _ hl.1.ne) (triple_ne hp))
  exact triple_entry hp 1 (congrFun ht 0)

theorem triple_shift_ne (hl : validQ lam) (hp : Triple (P 0) (P 1) (P 2)) :
    dot (cross P (moveRow lam P)) (moveRow (lam^2) P) ≠ 0 := by
  intro h
  let U := cross P (moveRow lam P)
  have hn : U ≠ 0 := cross_move_ne hl hp
  have he : cross U (moveRow lam U) = 0 := by
    unfold U
    rw [cross_move,move_mul,← sq]
    funext j
    rw [cross_triple,h,cross_dot_r,zero_mul,zero_mul,sub_zero]
    rfl
  apply hn
  apply dilation_kills hl hp
  intro i
  induction i with
  | zero => rw [pow_zero,move_self];exact cross_dot_l _ _
  | succ i ih =>
    have ht := move_perp lam ih
    rw [move_mul,← pow_succ] at ht
    exact perp_of_cross (by rw [cross_swap,he,neg_zero]) ht (move_ne hl.1.ne hn)

end CriticalFeedback.Reflection
