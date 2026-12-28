module

public import Solution.FiniteRows

/-! # Single shifted factor and the two lower values of the degree error -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData}

theorem FiniteData.ok.even_small (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (he : Even e.ℓ) (hd : l.δ a e < 2) :
    l.δ a e = 0 ∧ l.errU e = 0 ∧ l.errW e = 0 ∧
    ∃ f : ℝ, f ≠ 0 ∧ l.Y a = C f*hat (e.p₀ a/2) := by
  have hj := hg.p_even ha he
  have hb := (hg.basis_bounds ha).1
  obtain ⟨f,q₀,q₁,hy,hz,h₀,h₁,_⟩ := hl.even_pair ha hg he hj
  simp only [h₀ hd,h₁ (by omega),affine,map_zero,zero_mul,add_zero] at hy hz
  have hc := hl.Y_ne ha hg
  rw [hy] at hc
  have hf := left_ne_zero_of_mul hc
  have ht := hl.single ha hg (by omega) hy hz
  have hu := hl.dY ha hg
  rw [hy,natDegree_mul hf (hat_monic _).ne_zero,natDegree_C,hat_degree] at hu
  rw [natDegree_C] at ht
  have hh := (degreeErrors _ _ _ ha hg hl).2.2.2.1
  have hw := hl.2.2.1
  have hr : l.u.natDegree + l.errU e = e.R := by unfold errU;omega
  exact ⟨by omega,by omega,by omega,f,mt (congrArg C · |>.trans (map_zero C)) hf,hy⟩

theorem simpleCases : SimpleCases := by
  intro a e l ha hg hl
  obtain ⟨_,_,_,hk,ht⟩ := degreeErrors _ _ _ ha hg hl
  have hb := (hg.basis_bounds ha).1
  have hodd (he : Odd e.ℓ) : 3 ≤ l.δ a e := by
    by_contra! hd
    have hj := hg.p_odd ha he
    obtain ⟨f₀,f₁,q,hy,hz,hq,_⟩ := hl.odd_pair ha hg he hj
    rw [hq hd,map_zero,zero_mul,add_zero] at hy hz
    have hc := hl.Y_ne ha hg
    rw [hy] at hc
    have hm := hl.single ha hg (by omega) hy hz
    have hu := hl.dY ha hg
    rw [hy,natDegree_mul (left_ne_zero_of_mul hc) (hat_monic _).ne_zero,hat_degree] at hu
    unfold FiniteData.errU at hk
    omega
  refine ⟨hodd,fun he hh => ?_,fun hh => ?_,fun hh => by omega⟩
  · have := (hl.even_small ha hg he (by omega)).1
    omega
  have he := Nat.not_odd_iff_even.mp (show ¬Odd e.ℓ by intro ho;have := hodd ho;omega)
  obtain ⟨_,hu,hw,_⟩ := hl.even_small ha hg he (by omega)
  exact ⟨hu,hw⟩

theorem FiniteData.ok.high (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hd : 2 ≤ l.δ a e) :
    l.u.natDegree = e.R ∧ l.core.w.natDegree = e.j ∧ l.η.natDegree + l.δ a e = e.R := by
  obtain ⟨hu,hw⟩ := (simpleCases _ _ _ ha hg hl).2.2.2 hd
  have hk := (degreeErrors _ _ _ ha hg hl).2.2.2.1
  have h := hl.2.2.1
  have h' := hl.1.w_bound
  unfold errU at hu hk
  unfold errW at hw hk
  omega

end CriticalFeedback.Reflection
