module

public import Support.Lists
public import Solution.Columns

/-! # The two list lengths and finite differences about a moving center -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation

theorem Size.valid.n_eq {d : Size} (h : d.valid) : d.n = 2*d.L + d.e := by
  have he : d.n = 2*(2*d.a*d.b + d.a + d.e*d.b) + d.e := by
    unfold Size.n Size.m Size.p
    ring
  have := h.2.2.1
  unfold Size.L
  omega

theorem dimensions : Dimensions := by
  intro d h
  have he := h.n_eq
  have hm : d.n ≥ d.m*3 := by
    apply Nat.mul_le_mul_left d.m (show 3 ≤ d.p by unfold Size.p;have := h.2.1;omega)
  refine ⟨he,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Size.allowed,Size.centered,Size.moving,Size.typeM,Size.typeN,Size.typeO,
      Size.valid,Size.g,Size.dG,Size.D,Size.N,Size.p,Size.m,Nat.even_iff,Nat.odd_iff] at * <;>
    omega

variable (q c ε : ℝ)
@[expose] def diffOp : RPoly →ₗ[ℝ] RPoly where
  toFun := diff q c
  map_add' := by intro f g; rw [diff,diff,diff,add_comp,add_sub_add_comm,add_divByMonic]
  map_smul' := by
    intro a f
    change diff q c (a • f) = a • diff q c f
    rw [diff,diff,smul_eq_C_mul,mul_comp,C_comp,← mul_sub,← smul_eq_C_mul,smul_divByMonic]

@[expose] def entryOp (i : ℕ) : RPoly →ₗ[ℝ] RPoly :=
  ε ^ i • (diffOp q c ^ i)

theorem entryOp_apply (i : ℕ) (f : RPoly) : entryOp q c ε i f = entry q c ε i f := by
  rw [entryOp,LinearMap.smul_apply,smul_eq_C_mul,entry,pow_apply_eq_iterate]
  rfl

theorem mul_diff (f : RPoly) : (X - C c) * diff q c f = f.comp (φ q c 1) - f := by
  rw [diff,mul_divByMonic_eq_iff_isRoot]
  simp [IsRoot,eval_comp,φ]

theorem diff_power (k : ℕ) :
    diff q c ((X-C c)^(k+1)) = C (q^(k+1)-1) * (X-C c)^k := by
  apply mul_left_cancel₀ (monic_X_sub_C c).ne_zero
  rw [mul_diff,pow_comp,sub_comp,C_comp,X_comp,φ,pow_one,add_sub_cancel_left,mul_pow,
    ← map_pow,map_sub,map_one,pow_succ]
  ring

theorem differenceRule : DifferenceRule := by
  intro q c ε i k hik
  rw [entry]
  induction i generalizing ε with
  | zero => simp
  | succ i ih =>
    have hk : k-i = k-(i+1)+1 := by omega
    have hr : (diff q c)^[i] ((X-C c)^k) =
        C (∏ j ∈ Finset.range i, (q^(k-j)-1)) * (X-C c)^(k-i) := by
      have hu := ih 1 (by omega)
      simpa using hu
    rw [Function.iterate_succ_apply',hr,hk,← smul_eq_C_mul (∏ j ∈ Finset.range i, (q^(k-j)-1)),
      show diff q c = ⇑(diffOp q c) from rfl,map_smul,show ⇑(diffOp q c) = diff q c from rfl,
      diff_power,Finset.prod_range_succ,smul_eq_C_mul,hk,map_mul,map_mul]
    ring

end CriticalFeedback.Dilation

