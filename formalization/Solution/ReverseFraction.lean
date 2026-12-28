module

public import Solution.InverseNodes

/-! # The polynomial part at infinity and the reversed correction -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Bridge (inverseVar)
open CriticalFeedback.Dilation
variable {a s : ℕ} {P H u π₀ : RPoly} {f : RF} {ρ b : ℝ} {y χ : Weights a}

theorem polynomial_bound {J' : ℕ} {D : Nodes J'} {d : ℕ}
    (hp : P.natDegree ≤ d+1) (hs : s ≤ d)
    (hf : ∃ v, v.natDegree ≤ s ∧ f = embed v +
      partials D.z (fun i => D.ξ i * D.z i * P.eval (D.z i)))
    (hu : embed u = f - r₀ D * embed P) : u.natDegree ≤ d := by
  obtain ⟨v,hv,hf⟩ := hf
  have h₁ : RGrade ((J':ℤ)+d) (embed (nodeProduct D)*f) := by
    rw [hf,mul_add]
    exact ((factors_grade D.z).mul ((embed_grade v).mono (show (v.natDegree:ℤ) ≤ d by omega))).add
      ((partials_grade _ _).mono (by omega))
  have h₂ := (partials_grade D.z (fun i => D.ξ i * D.z i)).mul (embed_grade P)
  rw [mul_assoc] at h₂
  have h : RGrade ((J':ℤ)+d) (embed (nodeProduct D)*embed u) := by
    rw [hu,mul_sub];exact h₁.sub (h₂.mono (by omega))
  obtain ⟨r,hr,he⟩ := h
  have he := embed_injective (he.trans (map_mul ..).symm)
  rw [he] at hr
  by_cases hn : u = 0
  · simp [hn]
  have ht := hr.resolve_left (mul_ne_zero (node_ne D) hn)
  rw [natDegree_mul (node_ne D) hn,nodeDegree] at ht
  omega

theorem reciprocal_fraction (hx : ∀ i, ρ*y i ≠ 0)
    (hp : P.natDegree ≤ s+1+K₀ a) (hh : H = C b * reflect (s+1+K₀ a) P)
    (hf : ∃ v, v.natDegree ≤ s ∧ f = embed v +
      partials (nodes a y χ ρ).z (fun i =>
        (nodes a y χ ρ).ξ i * (nodes a y χ ρ).z i * P.eval ((nodes a y χ ρ).z i))) :
    ∃ π₀ : RPoly, π₀.natDegree ≤ s ∧ scalar b * reciprocal s f = embed π₀ +
      partials (fun i => ρ*y i) (fun i => χ i * H.eval (ρ*y i)) := by
  obtain ⟨v,hv,rfl⟩ := hf
  let x := fun i => ρ*y i
  let term i := C (b*x i ^ K₀ a*χ i*P.eval (x i)⁻¹) * geomPoly (s+1) (x i)
  refine ⟨C b * reflect s v + ∑ i, term i,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_reflect_le.trans (max_le le_rfl hv))) ?_
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (geomPoly_degree _ _)
  rw [reciprocal_eq,map_add,mul_add,inverse_reflect hv,mul_add,map_add,map_mul,← scalar_eq,
    add_assoc,partials,map_sum,mul_sum,mul_sum,map_sum,partials,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => reciprocal_mul hp rfl hh (hx i) (χ i))

theorem reciprocal_correction (hx : ∀ i, ρ*y i ≠ 0)
    (hp : P.natDegree ≤ s+1+K₀ a) (hh : H = C b * reflect (s+1+K₀ a) P)
    (hu : embed u = f - r₀ (nodes a y χ ρ) * embed P)
    (hf : scalar b * reciprocal s f = embed π₀ +
      partials (fun i => ρ*y i) (fun i => χ i * H.eval (ρ*y i))) :
    scalar b * reciprocal s (embed u) = embed π₀ + ∑ i,
      scalar (χ i) * (scalar (H.eval (ρ*y i)) -
        (scalar (ρ*y i) / tRF)^(K₀ a) * embed H) / (tRF - scalar (ρ*y i)) := by
  rw [reciprocal_eq] at hf
  rw [hu,reciprocal_eq,map_sub,mul_sub,mul_sub,hf,add_sub_assoc,map_mul,
    r₀,partials,partials,map_sum,sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  change _ - scalar b * (tRF^s * (inverseVar (scalar (-((ρ*y i)^(K₀ a))*χ i*(ρ*y i)⁻¹) /
    (tRF - scalar (ρ*y i)⁻¹)) * inverseVar (embed P))) = _
  rw [inverse_correction (hx i) _ hh hp,← sub_div,scalar_mul,mul_sub]

end CriticalFeedback.Reflection
