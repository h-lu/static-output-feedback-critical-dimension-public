module

public import Solution.ActualSamples

/-! # Powers of the coefficient index modulo lower derivatives -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n k j : ℕ} {Y Z : Vec n} {L : Submodule RPoly (Vec n)}

theorem scale_mem (h : Y ∈ L) (p : RPoly) : scaleV p Y ∈ L := L.smul_mem p h

theorem below_mem (Y : Vec n) (h : j < k) : sqV (deriv Y j) ∈ below Y k :=
  Submodule.subset_span ⟨_,h,rfl⟩

theorem below_mono (Y : Vec n) (h : j ≤ k) : below Y j ≤ below Y k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,rfl⟩
  exact below_mem _ (hr.trans_le h)

theorem below_deriv (Y : Vec n) (k : ℕ) : below (deriv Y 1) k ≤ below Y (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  rw [← deriv_add]
  exact below_mem _ (by omega)

/-- The operator with multiplier `(2j+π)^k` on coefficient j, written recursively
so that the derivative of highest order is explicit. -/
@[expose] def indexPower (π : ℕ) (Y : Vec n) : ℕ → Vec n
  | 0 => Y
  | k+1 => scaleV (C (π:ℝ)) (indexPower π Y k) +
    scaleV (C 2*X) (indexPower (π+2) (deriv Y 1) k)

theorem indexPower_coeff (π : ℕ) (Y : Vec n) (k : ℕ) (i : Fin n) (j : ℕ) :
    (indexPower π Y k i).coeff j = (↑(2*j+π:ℕ):ℝ)^k * (Y i).coeff j := by
  induction k generalizing π Y j with
  | zero => simp [indexPower]
  | succ k ih =>
    simp only [indexPower,Pi.add_apply,scaleV,coeff_add,mul_assoc,coeff_C_mul,ih]
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero,mul_zero,add_zero,zero_add]
      ring
    | succ j =>
      rw [coeff_X_mul,ih,show deriv Y 1 i = derivative (Y i) from rfl,coeff_derivative,
        show 2*j+(π+2) = 2*(j+1)+π by omega]
      push_cast
      ring

theorem indexPower_lower (π : ℕ) (Y : Vec n) (k : ℕ) :
    sqV (indexPower π Y k) - scaleV (C (2^k)*X^(2*k)) (sqV (deriv Y k)) ∈ below Y k := by
  induction k generalizing π Y with
  | zero => simp [indexPower]
  | succ k ih =>
    have he : sqV (indexPower π Y k) ∈ below Y (k+1) := by
      have ha := below_mono Y (Nat.le_succ k) (ih π Y)
      have hb := scale_mem (below_mem Y (Nat.lt_succ_self k)) (C (2^k)*X^(2*k))
      simpa only [sub_add_cancel] using (below Y (k+1)).add_mem ha hb
    have ho := below_deriv Y k (ih (π+2) (deriv Y 1))
    have ht := (below Y (k+1)).add_mem (scale_mem he (C (π:ℝ))) (scale_mem ho (C 2*X^2))
    convert ht using 1
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,scaleV,sqV,Function.comp_apply,indexPower,sqSub_add,
      sqSub_mul,sqSub_C,sqSub_X,← deriv_add,Nat.add_comm 1 k,mul_add 2 k,mul_one,pow_succ,
      map_mul]
    ring

theorem indexPower_mem (π : ℕ) (Y : Vec n) (h : j < k) :
    sqV (indexPower π Y j) ∈ below Y k := by
  have ha := below_mono Y h.le (indexPower_lower π Y j)
  have hb := scale_mem (below_mem Y h) (C (2^j)*X^(2*j))
  simpa only [sub_add_cancel] using (below Y k).add_mem ha hb

end CriticalFeedback.Dilation.Move
