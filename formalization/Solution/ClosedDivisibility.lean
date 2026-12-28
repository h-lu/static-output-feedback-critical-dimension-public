module

public import Solution.MomentSeparation

/-! # Closedness of divisibility under bounded degree on the dividend -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {P Q : ℕ → RPoly} {f g : RPoly} {n : ℕ}

theorem bounded_quotient (P Q : RPoly) (n : ℕ) :
    ∃ r : RPoly, r.natDegree ≤ n ∧ (Q.natDegree ≤ n → P ∣ Q → Q = P*r) := by
  by_cases h : Q.natDegree ≤ n ∧ P ∣ Q ∧ Q ≠ 0
  · obtain ⟨hd,⟨r,hr⟩,hn⟩ := h
    exact ⟨r,(natDegree_le_of_dvd (show r ∣ Q by rw [hr];exact dvd_mul_left _ _) hn).trans hd,
      fun _ _ => hr⟩
  exact ⟨0,by simp,fun hd hp => by rw [mul_zero];exact by_contra fun hn => h ⟨hd,hp,hn⟩⟩

theorem dvd_limit (hp : CoeffTendsto atTop P f) (hq : PolyLimit n Q g) (hf : f ≠ 0)
    (hd : ∀ᶠ i in atTop, P i ∣ Q i) : f ∣ g := by
  choose r hr he using fun i => bounded_quotient (P i) (Q i) n
  have hh : Q =ᶠ[atTop] fun i => P i*r i := by
    filter_upwards [hq.2.1,hd] with i hi hi' using he i hi hi'
  have hg (i) := grade_nat.mpr (hr i)
  by_cases hb : ∃ B : ℝ, 0 < B ∧ ∀ i, coeffNorm (r i) ≤ B
  · obtain ⟨B,hB,hb⟩ := hb
    obtain ⟨φ,U,hφ,hu⟩ := compact_poly r hg hB hb
    exact ⟨U,((hq.coeffs.congr hh).along hφ.tendsto_atTop).unique
      ((hp.along hφ.tendsto_atTop).mul hu.coeffs) .rfl⟩
  obtain ⟨φ,c,U,hφ,hc,hu,hn⟩ := escape_poly hg hb
  have h := ((hq.coeffs.along hφ.tendsto_atTop).C_mul hc).unique
    ((hp.along hφ.tendsto_atTop).mul hu.coeffs) (by
      filter_upwards [hφ.tendsto_atTop.eventually hh] with i hi
      rw [hi,mul_left_comm])
  rw [map_zero,zero_mul] at h
  exact False.elim (mul_ne_zero hf (of_norm_one hn) h.symm)

theorem closedDivisibility : ClosedDivisibility :=
  fun _ _ _ _ _ _ hp => dvd_limit hp.coeffs

end CriticalFeedback.Reflection
