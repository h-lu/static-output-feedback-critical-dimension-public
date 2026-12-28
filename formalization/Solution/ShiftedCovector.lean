module

public import Solution.DeletedIncidence

/-! # Shifting the common covector by one step -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n : ℕ} {q : ℝ} {s : Lists} {x : Sample s}

@[expose] def dilHom (q : ℝ) : RPoly →+* RPoly := compRingHom (C q * X)

theorem dilHom_def (q : ℝ) (f : RPoly) : dilHom q f = dilate q f := rfl
@[simp] theorem dilHom_C (q c : ℝ) : dilHom q (C c) = C c := C_comp
@[simp] theorem dilHom_X (q : ℝ) : dilHom q X = C q * X := X_comp
@[simp] theorem dilHom_one (f : RPoly) : dilHom 1 f = f := by simp [dilHom_def,dilate]

theorem dilHom_mul (q r : ℝ) (f : RPoly) : dilHom q (dilHom r f) = dilHom (r*q) f := by
  simp only [dilHom_def,dilate,comp_assoc,mul_comp,C_comp,X_comp,map_mul,mul_assoc]

theorem dilHom_inv (hq : q ≠ 0) (f : RPoly) : dilHom q⁻¹ (dilHom q f) = f := by
  rw [dilHom_mul,mul_inv_cancel₀ hq,dilHom_one]

theorem dilHom_step (q : ℝ) (Y : Vec n) (i : ℕ) (j : Fin n) :
    dilHom q (step q Y i j) = step q Y (i+1) j := by
  change dilHom q (dilHom (q^i) (Y j)) = dilHom (q^(i+1)) (Y j)
  rw [dilHom_mul,pow_succ]

theorem dilHom_applyV (q : ℝ) (U Y : Vec n) :
    dilHom q (applyV U Y) = applyV (dil q U) (dil q Y) := by
  simp only [applyV,map_sum,map_mul,dil,Function.comp_apply,dilHom_def]

theorem dil_step (q : ℝ) (Y : Vec n) (i : ℕ) :
    dil q (step q Y i) = step q Y (i+1) := funext (dilHom_step q Y i)

theorem step_zero (q : ℝ) (Y : Vec n) : step q Y 0 = Y := by
  simp [step,dil,Function.comp_def,dilate]

theorem sampleAt.shiftF (hx : sampleAt s q x) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ s.f) :
    applyV (dil q (covector s q x)) (step q x.rows.F r) = 0 := by
  have h := congrArg (dilHom q) (hx.F (r-1) (by omega))
  rwa [dilHom_applyV,dil_step,Nat.sub_add_cancel hr,map_zero] at h

theorem sampleAt.shiftG (hx : sampleAt s q x) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ s.g) :
    applyV (dil q (covector s q x)) (step q x.rows.G r) = 0 := by
  have h := congrArg (dilHom q) (hx.G (r-1) (by omega))
  rwa [dilHom_applyV,dil_step,Nat.sub_add_cancel hr,map_zero] at h

theorem sampleAt.shift (hx : sampleAt s q x) (Y : Vec s.n) :
    C (q^s.pow) * X^s.pow * applyV (dil q (covector s q x)) Y =
      C x.σ * (baseMat s.f s.g 1 q x.rows Y).det := by
  have he (i : Fin s.n) :
      C (q^s.pow) * X^s.pow * dil q (covector s q x) i =
        C x.σ * (baseMat s.f s.g 1 q x.rows (unitV i)).det := by
    have hi := congrArg (dilHom q) (hx.apply (unitV i))
    rw [applyV_unitV,map_mul,map_pow,dilHom_X,mul_pow,← map_pow,map_mul,dilHom_C,
      common,RingHom.map_det,RingHom.mapMatrix_apply] at hi
    convert hi using 3
    congr 1
    ext j u : 1
    simp only [Matrix.map_apply,of_apply,baseMat]
    split_ifs <;> first | exact (dilHom_step q _ _ _).symm | simp [unitV,apply_ite (dilHom q)]
  rw [base_expansion _ (by rfl : s.n = s.f+s.g+1),applyV,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,he,mul_assoc]

end CriticalFeedback.Dilation
