module

public import Solution.AdjacentMatrices

/-! # Grades after removing prefix powers -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
variable {a b k l : ℕ}

theorem ν_left (k l : ℕ) : ν (k+1) l = ν k l + k := by
  rw [ν,ν,Nat.choose_succ_succ,Nat.choose_one_right];ac_rfl

theorem ν_right (k l : ℕ) : ν k (l+1) = ν k l + l := by
  rw [ν,ν,Nat.choose_succ_succ,Nat.choose_one_right];ac_rfl

theorem spanGrade_left (a b k l : ℕ) :
    spanGrade a b (k+1) l = spanGrade a b k l + a - k := by
  unfold spanGrade cap
  rw [ν_left]
  push_cast
  ring

theorem spanGrade_right (a b k l : ℕ) :
    spanGrade a b k (l+1) = spanGrade a b k l + b - l := by
  unfold spanGrade cap
  rw [ν_right]
  push_cast
  ring

theorem cap_nonneg (ha : k ≤ a+1) (hb : l ≤ b+1) :
    0 ≤ cap a b k l := by
  unfold cap ν
  push_cast
  rw [mul_add,choose2_cast,choose2_cast]
  have hk : 0 ≤ (a:ℤ) - (k-1:ℤ) := by omega
  have hl : 0 ≤ (b:ℤ) - (l-1:ℤ) := by omega
  nlinarith [(mul_nonneg (Int.natCast_nonneg k) hk),(mul_nonneg (Int.natCast_nonneg l) hl)]

variable {s : Lists}

theorem Lists.valid.cap_eq (h : s.valid) : cap s.dF s.dG s.f s.g = s.h := by
  obtain ⟨_,_,hf,hg⟩ := h
  unfold cap ν Lists.h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : s.f ≤ s.dF+1),
    Nat.cast_sub (by omega : s.g ≤ s.dG+1),mul_add,choose2_cast,choose2_cast]
  push_cast
  ring

theorem Lists.valid.span (h : s.valid) :
    spanGrade s.dF s.dG s.f s.g = (s.h:ℤ) + s.pow := by
  rw [spanGrade,h.cap_eq]; rfl

theorem Lists.valid.j (h : s.valid) : (s.jGrade:ℤ) = s.h + (s.dF:ℤ) - 2*s.f := by
  have hc := cap_nonneg (k := s.f+1) (Nat.succ_le_succ h.2.2.1)
    (Nat.le_succ_of_le h.2.2.2)
  have he := spanGrade_left s.dF s.dG s.f s.g
  rw [h.span,spanGrade,ν_left,Lists.pow] at he
  unfold Lists.jGrade
  omega

theorem Lists.valid.w (h : s.valid) : (s.wGrade:ℤ) = s.h + (s.dG:ℤ) - 2*s.g := by
  have hc := cap_nonneg (Nat.le_succ_of_le h.2.2.1)
    (k := s.f) (l := s.g+1) (Nat.succ_le_succ h.2.2.2)
  have he := spanGrade_right s.dF s.dG s.f s.g
  rw [h.span,spanGrade,ν_right,Lists.pow] at he
  unfold Lists.wGrade
  omega

theorem Lists.valid.powF (h : s.valid) : ν (s.f-1) s.g + s.f = s.pow + 1 := by
  have he := ν_left (s.f-1) s.g
  rw [Nat.sub_add_cancel h.1] at he
  unfold Lists.pow
  have := h.1
  omega

theorem Lists.valid.powG (h : s.valid) : ν s.f (s.g-1) + s.g = s.pow + 1 := by
  have he := ν_right s.f (s.g-1)
  rw [Nat.sub_add_cancel h.2.1] at he
  unfold Lists.pow
  have := h.2.1
  omega

theorem Lists.valid.j₀ (h : s.valid) :
    cap s.dF s.dG (s.f-1) s.g = s.j₀ ∧ (s.j₀:ℤ) = s.h + 2*(s.f:ℤ) - s.dF - 2 := by
  have he := spanGrade_left s.dF s.dG (s.f-1) s.g
  rw [Nat.sub_add_cancel h.1,h.span,spanGrade] at he
  have hc := cap_nonneg (Nat.le_succ_of_le (le_trans (Nat.sub_le s.f 1) h.2.2.1))
    (Nat.le_succ_of_le h.2.2.2)
  have := h.powF
  have := h.1
  unfold Lists.j₀
  omega

theorem Lists.valid.w₀ (h : s.valid) :
    cap s.dF s.dG s.f (s.g-1) = s.w₀ ∧ (s.w₀:ℤ) = s.h + 2*(s.g:ℤ) - s.dG - 2 := by
  have he := spanGrade_right s.dF s.dG s.f (s.g-1)
  rw [Nat.sub_add_cancel h.2.1,h.span,spanGrade] at he
  have hc := cap_nonneg (Nat.le_succ_of_le h.2.2.1)
    (Nat.le_succ_of_le (le_trans (Nat.sub_le s.g 1) h.2.2.2))
  have := h.powG
  have := h.2.1
  unfold Lists.w₀
  omega

variable {p : RPoly} {t : ℤ}

theorem Xpow_div (hd : X^k ∣ p) : X^k * (p /ₘ X^k) = p := by
  obtain ⟨g,rfl⟩ := hd
  rw [mul_divByMonic_cancel_left _ (monic_X_pow _)]

theorem grade.strip (h : grade t (X^k*p)) : grade (t-k) p := by
  by_cases hp : p = 0
  · exact Or.inl hp
  rcases h with h|h
  · exact (mul_ne_zero (pow_ne_zero k X_ne_zero) hp h).elim
  rw [natDegree_X_pow_mul k hp] at h
  right; omega

theorem grade.unscale {c : ℝ} (h : grade t (C c*p)) (hc : c ≠ 0) : grade t p := by
  rcases h with h|h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr hc))
  exact Or.inr (by rwa [natDegree_C_mul hc] at h)

theorem grade.quot (h : grade t p) (hd : X^k ∣ p) : grade (t-k) (p /ₘ X^k) :=
  grade.strip (by rwa [Xpow_div hd])

end CriticalFeedback.Dilation
