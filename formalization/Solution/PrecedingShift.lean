module

public import Solution.LeadingShift

/-! # Moving the row at shift zero to the front -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {n k l : ℕ} {q : ℝ} {s : Lists} {x : Sample s}

theorem det_move_rev (M N : Form n) (i j : Fin n) (k : ℕ) (hij : j.val = i.val+k)
    (hi : M i = N j)
    (h : ∀ x y : Fin n,
      (x.val < i.val ∧ y.val = x.val ∨
       i.val < x.val ∧ x.val ≤ j.val ∧ y.val+1 = x.val ∨
       j.val < x.val ∧ y.val = x.val) → M x = N y) :
    N.det = C (sign k) * M.det := by
  rw [det_move M N i j k hij hi h,← mul_assoc,← map_mul,sign_sq,map_one,one_mul]

theorem preceding_det (q : ℝ) (H : Generators s.n) :
    (baseMat s.f s.g 1 q H H.F).det =
      C (sign (s.f+s.g)) * (shiftRows (s.f+1) q (nextG q H)).det := by
  let i : Fin s.n := ⟨0,by unfold Lists.n;omega⟩
  let j : Fin s.n := ⟨s.f+s.g,by unfold Lists.n;omega⟩
  have hi : i.val = 0 := rfl
  have hj : j.val = s.f+s.g := rfl
  have hn : s.n = s.f+s.g+1 := rfl
  apply det_move_rev _ _ i j _ (by omega)
  · rw [baseMat_last _ _ hj]
    simp [shiftRows,of_row,hi,step_zero,nextG]
  intro x y h
  funext u
  simp only [shiftRows,of_apply,nextG,baseMat,step_dil]
  split_ifs <;> first | omega | congr 1
  all_goals omega

theorem preceding_del (hn : n = k+l+2) (q : ℝ) (H : Generators n) (Y : Vec n) :
    (delMat k l q H H.F Y).det =
      C (sign (k+l)) * (baseMat (k+1) l 0 q (nextG q H) Y).det := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨k+l,by omega⟩
  have hi : i.val = 0 := rfl
  have hj : j.val = k+l := rfl
  apply det_move_rev _ _ i j _ (by omega)
  · rw [delMat_first _ _ _ hj]
    simp [baseMat,of_row,hi,step_zero,nextG]
  intro x y h
  funext u
  simp only [baseMat,of_apply,nextG,delMat,step_dil,Nat.add_zero]
  split_ifs <;> first | omega | rfl | congr 1
  all_goals omega

theorem Lists.valid.spanF (hs : s.valid) :
    spanGrade s.dF s.dG (s.f+1) s.g = ((s.jGrade+s.f+s.pow : ℕ):ℤ) := by
  rw [spanGrade_left,hs.span]
  have := hs.j
  omega

theorem Lists.valid.spanG (hs : s.valid) :
    spanGrade s.dF s.dG s.f (s.g+1) = ((s.wGrade+s.g+s.pow : ℕ):ℤ) := by
  rw [spanGrade_right,hs.span]
  have := hs.w
  omega

namespace Centered

theorem raw_leading (hs : s.valid) (hx : sampleAt s q x) :
    let r := s.jGrade+s.f+s.pow
    (baseMat s.f s.g 1 q x.rows x.rows.F).det.coeff r =
      sign s.f * q^(TG s) * (common s q x.rows (step q x.rows.F s.f)).coeff r := by
  have hn : s.n = s.f+1+s.g := by unfold Lists.n;omega
  dsimp only
  rw [preceding_det (s := s),coeff_C_mul,leading_shiftRows q hn hx.1.1 hx.1.2.1 hs.spanF,
    common_F_eq,shiftRows_eq,coeff_C_mul,sign_mul,TG]
  ring

theorem backward_grade (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    X^s.f * backward s q x = applyV (dil q (covector s q x)) x.rows.F ∧
      grade s.jGrade (backward s q x) := by
  let B := applyV (dil q (covector s q x)) x.rows.F
  have hb : indexedRow s.dF x.rows.F x.rows.F := by
    simpa only [step_zero] using indexedRow.step hx.1.1 q 0
  have hh : X^(ν (s.f+1) s.g) ∣ (baseMat s.f s.g 1 q x.rows x.rows.F).det ∧
      grade (spanGrade s.dF s.dG (s.f+1) s.g) (baseMat s.f s.g 1 q x.rows x.rows.F).det :=
    base_bounds (k := s.f) (l := s.g) (p := some true) (Y := x.rows.F)
      rfl q 1 hx.1.1 hx.1.2.1 hb
  obtain ⟨D,hd⟩ := hh.1
  rw [ν_left,pow_add] at hd
  have he := hx.shift x.rows.F
  rw [hd] at he
  have hn := pow_ne_zero s.pow hq.ne
  have hdv : X^s.f ∣ B := by
    refine ⟨C (q^s.pow)⁻¹ * (C x.σ*D),?_⟩
    have hh' : C (q^s.pow) * B = C x.σ * (X^s.f*D) := by
      apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
      unfold B
      unfold Lists.pow at he ⊢
      linear_combination he
    apply mul_left_cancel₀ (C_ne_zero.mpr hn)
    rw [show C (q^s.pow) * B = _ from hh',mul_left_comm (X^s.f) (C _),
      ← mul_assoc (C (q^s.pow)),← map_mul,mul_inv_cancel₀ hn,map_one,one_mul,mul_left_comm]
  refine ⟨Xpow_div hdv,?_⟩
  have h := hh.2.scale x.σ
  rw [← hx.shift,mul_assoc,hs.spanF] at h
  exact (((h.unscale hn).strip).quot hdv).mono (by omega)

end Centered
end CriticalFeedback.Dilation
