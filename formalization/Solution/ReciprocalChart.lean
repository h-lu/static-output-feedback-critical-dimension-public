module

public import Solution.NormalizeChart

/-! # The two polynomial divisibilities for the same normalized data -/
public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Reflection
variable {a : ℕ} {ρ lam β : ℝ} {M : Moments ℝ a} {y χ : Weights a}

theorem Rule.nodes_ne (h : Rule a M y χ) (hr : 0 < ρ) (i : Fin (J a)) :
    ρ*y i ≠ 0 := (mul_pos hr (h.2.1 i).1).ne'

theorem reciprocalChart : ReciprocalChart := by
  intro a M y χ ρ lam β l e c W₀ U w Z ha hr hp hl he hg hb ht hc hs
  have hd := hr.valid hp
  obtain ⟨b,t,r,hb',ht',hr',hx⟩ := core_normalize he ht hc
  let x := normalizedCore l c W₀ b t r
  let f := scalar (b*r^2) * embed c * w
  let β' := b^2*t*r^3*β
  let Z' := scalar (b^2*t*r^3)*Z
  obtain ⟨hf,u,hu,hdiv,_⟩ := finiteChart a (J a) _ lam β l e c W₀ U w Z ha hd hl he hg hb ht hc hs
  let u' := C (b*r^2)*u
  have hu' : ChartInput a e y χ ρ lam x u' β' f Z' := by
    refine ⟨hx,?_,?_,?_,?_,hs.correction_regular _⟩
    · unfold x
      rw [normalized_D,normalized_Y]
      exact normalized_finite hdiv b t r
    · unfold x f
      rw [normalized_P,mul_assoc]
      exact normalized_correction hu _
    · unfold x f
      rw [normalized_D,normalized_Y,mul_assoc (scalar _) (embed c)]
      exact normalized_scalar hl.1.ne (reduced_equation hl.1.ne hc hs) b t r
    unfold x f
    rw [normalized_P,mul_assoc]
    exact normalized_fractions hf _
  obtain ⟨π₀,hv,hr''⟩ := hu'.finish ha hg hl.1.ne (hr.nodes_ne hp)
  exact ⟨⟨x,u',π₀,β'⟩,b,t,r,hb',ht',hr',rfl,rfl,hv,hu'.2.2.1,hu'.2.2.2.1,hr''⟩

end CriticalFeedback.Reflection
