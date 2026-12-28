module

public import Solution.DeletedGrades

/-! # Endpoint values and lower derivatives for the extra covector -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)} {T : Form (layout d).n}

theorem fullLimit.Z_kills (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    {Y : Vec (layout d).n} (he : insertV T (sqV Y) = 0) : applyV (Z₀ d z) Y = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero (lam d) (X_ne_zero (R := ℝ)))
  rw [h.Z_test hd hm,h.swap hd hm,test,he,applyV_comm,applyV_zero,neg_zero,mul_zero]
  simp [parity]

theorem fullLimit.odd_values (h : fullLimit d γ z T) (hd : d.valid) (ho : d.typeO) :
    2 ≤ (layout d).g ∧ applyV (Z₀ d z) z.v.Cprev = E d ∧
      (∀ i < nD (layout d), applyV (Z₀ d z) (deriv z.v.rows.D i) = 0) ∧
      grade ((ell d:ℤ)-3) (applyV (Z₀ d z) z.v.Dstar) := by
  have hm : d.moving := .inl ho
  have hg : 2 ≤ (layout d).g := by rw [layout_O ho];exact ho.2.1
  have hl : lam d = 1 := (lam_eq hd hm).trans ho.1
  have hc := h.Z_test hd hm z.v.Cprev
  rw [h.C_test hd hm hg,hl,pow_one,Nat.sub_self,parity,ite_eq_left rfl,evenPart_sqSub] at hc
  have hk (i) (hi : i < nD (layout d)) : applyV (Z₀ d z) (deriv z.v.rows.D i) = 0 := by
    by_cases hj : i < nD (layout d)-1
    · exact h.Z_kills hd hm ((insertion d hd hm _ _ _ h).2.2.2.2.2.2.2 i hj)
    rw [show i = nD (layout d)-1 by omega]
    have ht := h.Z_test hd hm z.v.Dprev
    rw [h.D_test hd hm,hl,pow_one,Nat.sub_self,parity,ite_eq_left rfl,evenPart_X_sqSub] at ht
    exact (mul_eq_zero.mp ht).resolve_left X_ne_zero
  refine ⟨hg,mul_left_cancel₀ X_ne_zero hc,hk,?_⟩
  have hr := (endpoints d hd hm _ _ _ h.second).2.2.2.1.2.2.2
  obtain ⟨hx,hy⟩ := (gradeTable d hd hm).2.2.2.2.2.2.2.2.2.2.2.1 ho
  apply ((h.Z_grade hd hm).saving_int hr hk).mono
  rw [zGrade,ite_eq_left ho.1]
  omega

theorem fullLimit.mixed_values (h : fullLimit d γ z T) (hd : d.valid) (hm : d.moving)
    (he : d.e = 0) :
    applyV (Z₀ d z) z.v.Dprev = E d ∧
      (∀ i < nC (layout d), applyV (Z₀ d z) (deriv z.v.rows.C i) = 0) ∧
      grade ((ell d:ℤ)-yDef d-1+xDef d) (applyV (Z₀ d z) z.v.Cstar) := by
  have hl : lam d = 0 := (lam_eq hd hm).trans he
  have hc := h.Z_test hd hm z.v.Dprev
  rw [h.D_test hd hm,hl,pow_zero,one_mul,Nat.sub_zero,parity,ite_eq_right one_ne_zero,
    oddPart_X_sqSub] at hc
  have hk (i) (hi : i < nC (layout d)) : applyV (Z₀ d z) (deriv z.v.rows.C i) = 0 := by
    by_cases hj : i < nC (layout d)-1
    · exact h.Z_kills hd hm ((insertion d hd hm _ _ _ h).2.2.2.2.2.2.1 i hj)
    have hg : 2 ≤ (layout d).g := by unfold nC at hi; omega
    rw [show i = nC (layout d)-1 by omega]
    have ht := h.Z_test hd hm z.v.Cprev
    rw [h.C_test hd hm hg,hl,pow_zero,one_mul,Nat.sub_zero,parity,ite_eq_right one_ne_zero,
      oddPart_sqSub] at ht
    exact ht
  refine ⟨hc,hk,?_⟩
  have hr := (endpoints d hd hm _ _ _ h.second).2.2.2.1.2.2.1
  apply ((h.Z_grade hd hm).saving_int hr hk).mono
  rw [zGrade,ite_eq_right (show d.e ≠ 1 by omega)]
  omega

theorem deletedCovector : DeletedCovector := by
  intro d hd hm γ z hz
  obtain ⟨T,h⟩ := hz.full hd hm
  exact ⟨h.exactZ hd hm,h.Z_grade hd hm,h.Z_next hd hm,h.odd_values hd,h.mixed_values hd hm⟩

end CriticalFeedback.Dilation.Move
