module

public import Solution.CombinedBound

/-! # Isolating a high coefficient of G by a polynomial in the shift -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℝ} {k : ℕ} {x : Sample s}

@[expose] def isolate (s : Lists) (q : ℝ) (k : ℕ) :=
  Lagrange.nodal (Ioc k s.dG) (fun i => q^i)

theorem isolate_ne (s : Lists) (hq : validQ q) (k : ℕ) :
    (isolate s q k).eval (q^k) ≠ 0 := by
  simp only [isolate,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_ne_zero_iff.mpr fun _ hi => sub_ne_zero.mpr
    (fun he => (mem_Ioc.mp hi).1.ne (hq.powers he))

theorem isolate_grade (hx : sampleAt s q x) (k : ℕ) :
    gradeV k (action q (isolate s q k) x.rows.G) := by
  refine gradeV_nat.mpr fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [action_coeff]
  by_cases hl : j ≤ s.dG
  · have hz : (isolate s q k).eval (q^j) = 0 := Lagrange.eval_nodal_at_node
      (v := fun i => q^i) (mem_Ioc.mpr ⟨hj,hl⟩)
    rw [hz,zero_mul]
  rw [(hx.1.2.1 i).coeff_zero (by omega),mul_zero]

theorem isolate_top (hs : s.valid) (hx : sampleAt s q x) (k : ℕ) :
    (applyV (covector s q x) (action q (isolate s q k) x.rows.G)).coeff (s.h+k) =
      (isolate s q k).eval (q^k) *
        (applyV (constV (vCoeff (covector s q x) s.h)) x.rows.G).coeff k := by
  rw [applyV,applyV,finsetSum_coeff,finsetSum_coeff,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul_add_eq_of_natDegree_le (gradeV_nat.mp (hx.Ugrade hs) i)
    (gradeV_nat.mp (isolate_grade hx k) i),action_coeff]
  simp only [constV,Function.comp_apply,coeff_C_mul,vCoeff,mul_left_comm]

theorem isolate_eq (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) (hb : x.β = 1)
    (hk : jBase s ≤ k) :
    (applyV (constV (vCoeff (covector s q x) s.h)) x.rows.G).coeff k =
      ((isolate s q k).coeff s.g / (isolate s q k).eval (q^k)) * x.W.coeff (s.h+k-s.g) := by
  have hd := hs.w
  have hg := hs.2.2.2
  unfold jBase at hk
  have hp : (isolate s q k).natDegree ≤ s.g := by
    rw [isolate,Lagrange.natDegree_nodal,Nat.card_Ioc];omega
  apply mul_left_cancel₀ (isolate_ne s hq k)
  rw [← isolate_top hs hx,action_apply hx.G hp,hx.W,hb,map_one,one_mul,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left (by omega),← mul_assoc,mul_div_cancel₀ _ (isolate_ne s hq k)]

theorem top_G_limit {X : ℕ → Sample s} {W : RPoly}
    (hs : s.valid) (hq : validQ q) (hx : ∀ i, sampleAt s q (X i)) (hb : ∀ i, (X i).β = 1)
    (hw : PolyLimit s.wGrade (fun i => (X i).W) W) (hl : W.natDegree < s.wGrade)
    (hk : jBase s ≤ k) :
    Tendsto (fun i => (applyV (constV (vCoeff (covector s q (X i)) s.h)) (X i).rows.G).coeff k)
      atTop (𝓝 0) := by
  have hd := hs.w
  have ht := (hw.coeffs (s.h+k-s.g)).const_mul
    ((isolate s q k).coeff s.g / (isolate s q k).eval (q^k))
  have he : W.natDegree < s.h+k-s.g := by unfold jBase at hk;omega
  rw [coeff_eq_zero_of_natDegree_lt he,mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i => (isolate_eq hs hq (hx i) (hb i) hk).symm)

end CriticalFeedback.Dilation.Move

