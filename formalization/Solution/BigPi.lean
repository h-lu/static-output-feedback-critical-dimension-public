module

public import Solution.ReverseScalar

/-! # The same polynomial represents the product in both charts -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {ρ lam : ℝ} {e : Grades} {y χ : Weights a} {v : Chart} {f : RF}

theorem partial_divided (H : RPoly) (x c : ℝ) :
    scalar (c * H.eval x) / (tRF - scalar x) =
      embed (C c * divided H x) + embed H * (scalar c / (tRF - scalar x)) := by
  have h := congrArg embed (divided_mul H x)
  rw [map_mul,map_sub,map_sub,← scalar_eq,← scalar_eq,← show tRF = embed X from rfl] at h
  rw [map_mul,← scalar_eq,scalar_mul]
  field_simp [t_sub_ne x]
  linear_combination -scalar c * h

theorem big_atZero (hx : ∀ i, ρ*y i ≠ 0)
    (hf : scalar (lam^(e.M a)) * reciprocal e.s₀ f =
      embed v.π₀ + partials (fun i => ρ*y i)
        (fun i => χ i * (v.core.H e a lam).eval (ρ*y i))) :
    ∃ g ∈ atZero.ring, scalar (lam^(e.M a)) * reciprocal e.s₀ f =
      embed (v.bigPi a e y χ ρ lam) + embed (v.core.H e a lam) * g := by
  refine ⟨partials (fun i => ρ*y i) χ,⟨_,partials_val (fun i => (hx i).symm) χ⟩,?_⟩
  rw [hf,Chart.bigPi,map_add,map_sum,add_assoc,partials,partials,mul_sum,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => partial_divided _ _ _)

theorem big_awayZero (hu : v.u.natDegree ≤ e.s₀+K₀ a) (h : v.reversal a e y χ ρ lam) :
    ∃ g ∈ awayZero.ring, scalar (lam^(e.M a)) * reciprocal e.s₀ (embed v.u) =
      embed (v.bigPi a e y χ ρ lam) + embed (v.core.H e a lam) * g := by
  let r := ∑ i, C (χ i) * geomPoly (K₀ a) (ρ*y i)
  refine ⟨_,away_div_pow r (K₀ a),?_⟩
  have he := congrArg embed (reversed_big hu h)
  rw [Chart.scaled,reflect_C_mul,map_mul,← scalar_eq,← inverse_reflect hu,map_add,map_mul,
    map_mul,map_pow,← show tRF = embed X from rfl,pow_add] at he
  rw [reciprocal_eq]
  field_simp [tRF_ne]
  unfold r
  linear_combination he

theorem finite_quotient {Y D W u : RPoly} {β : ℝ} (hl : lam ≠ 0) (h : finiteDiv lam β D Y W u) :
    ∃ Z, Bridge.inverseVar Z / tRF ∈ awayZero.ring ∧
      embed u * stretch lam (embed u) * embed W / scalar lam =
        scalar β * embed Y - Z * embed D := by
  obtain ⟨q,hq⟩ := h
  refine ⟨-embed q,?_,?_⟩
  · rw [map_neg,neg_div,div_eq_mul_inv]
    apply awayZero.ring.neg_mem
    exact awayZero.ring.mul_mem (away_inverse _) (by
      simpa only [pow_one,map_one,one_div] using away_div_pow 1 1)
  have he := congrArg embed hq
  rw [map_sub,map_mul,map_mul,map_mul,map_mul,map_mul,← scalar_eq,← scalar_eq,scalar_inv] at he
  rw [stretch_poly hl]
  linear_combination he

end CriticalFeedback.Reflection
