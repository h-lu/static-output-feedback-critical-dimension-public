module

public import Solution.PolynomialPath

/-! # The moving targets as fixed polynomial quotients -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {s : Lists} {H : Generators s.n} {q : ℝ} {x : Sample s}

@[expose] def makeSample (s : Lists) (q : ℝ) (H : Generators s.n) (σ α β : ℝ) : Sample s :=
  ⟨H,σ,α,β,C (σ/α) * (common s q H (step q H.F s.f) /ₘ X^(s.pow+s.f)),
    C (σ/β) * (common s q H (step q H.G s.g) /ₘ X^(s.pow+s.g))⟩

theorem common_F_dvd (q : ℝ) (hf : gradeV s.dF H.F) (hg : gradeV s.dG H.G) :
    X^(s.pow+s.f) ∣ common s q H (step q H.F s.f) := by
  rw [Lists.pow,← ν_left]
  exact (base_bounds (k := s.f) (l := s.g) (p := some true) rfl q 0 hf hg
    (Y := step q H.F s.f) (indexedRow.step hf q s.f)).1

theorem common_G_dvd (q : ℝ) (hf : gradeV s.dF H.F) (hg : gradeV s.dG H.G) :
    X^(s.pow+s.g) ∣ common s q H (step q H.G s.g) := by
  rw [Lists.pow,← ν_right]
  exact (base_bounds (k := s.f) (l := s.g) (p := some false) rfl q 0 hf hg
    (Y := step q H.G s.g) (indexedRow.step hg q s.g)).1

theorem common_quotient {f : RPoly} {b k : ℕ} {σ α : ℝ}
    (hα : α ≠ 0) (hd : X^(b+k) ∣ f) :
    C σ * f = X^b * (C α * X^k * (C (σ/α) * (f /ₘ X^(b+k)))) := by
  calc
    _ = (C α * C (σ/α)) * (X^(b+k) * (f /ₘ X^(b+k))) := by
      rw [Xpow_div hd,← map_mul,mul_div_cancel₀ _ hα]
    _ = _ := by rw [pow_add];ring

theorem makeSample_at (q : ℝ) (hh : paired s.dF s.dG H) {σ α β : ℝ}
    (hσ : σ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    sampleAt s q (makeSample s q H σ α β) := by
  refine ⟨hh,hσ,hα,hβ,?_⟩
  have h := common_apply (x := makeSample s q H σ α β) (q := q) hh.1 hh.2.1
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
    rw [h]
    exact common_quotient hα (common_F_dvd q hh.1 hh.2.1)
  · apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
    rw [h]
    exact common_quotient hβ (common_G_dvd q hh.1 hh.2.1)

theorem sampleAt.make (hx : sampleAt s q x) : makeSample s q x.rows x.σ x.α x.β = x := by
  have he := makeSample_at q hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
  have hj := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hx.2.2.1) (pow_ne_zero s.f X_ne_zero))
    (he.J.symm.trans hx.J)
  have hw := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hx.2.2.2.1) (pow_ne_zero s.g X_ne_zero))
    (he.W.symm.trans hx.W)
  change (⟨x.rows,x.σ,x.α,x.β,(makeSample s q x.rows x.σ x.α x.β).J,
    (makeSample s q x.rows x.σ x.α x.β).W⟩ : Sample s) = x
  rw [hj,hw]

theorem quotient_coeff {p : RPoly} {k : ℕ} (hd : X^k ∣ p) (j : ℕ) :
    (p /ₘ X^k).coeff j = p.coeff (j+k) := by
  rw [← coeff_X_pow_mul (p /ₘ X^k) k j,Xpow_div hd]

theorem pathCoeffs.quotient {u : ℝ → RPoly} {k : ℕ} (h : pathCoeffs u)
    (hd : ∀ t, X^k ∣ u t) : pathCoeffs fun t => u t /ₘ X^k := by
  intro j
  simp_rw [quotient_coeff (hd _)]
  exact h _

end CriticalFeedback.Dilation
