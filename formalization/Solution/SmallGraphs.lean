module

public import Solution.GraphLeading

/-! # Empty and one-dimensional middle blocks -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

theorem scaled_power_pair (j : ℕ) (ξ : ℝ) :
    algebraMap ℝ RF ξ * t^(j+1) =
      pairValue (embed (C ξ * gapPoly j)) (embed (C ξ * P j)) := by
  rw [power_pair,pair_eval,pair_eval,map_mul embed,map_mul embed,embed_C,map_mul,map_mul,
    cover_real]
  ring

theorem smallGraphs : SmallGraphs := by
  intro d l q c G hd hq hg hr
  have ha := hd.a_lt_L
  have he := hg.2.2.2.2
  have hn := exponent_eq hd hg.1
  have ht : l.r = 1 := by
    by_contra h
    have hz : l.r = 0 := by omega
    let j := exponentN d l - 1
    rw [hz,show exponentN d l = j+1 by unfold j;omega,scaled_power_pair,liftedDet,
      det_isEmpty,mul_one] at he
    have hp : pull G.w = pairValue (embed G.w) 0 := by
      rw [pair_eval,cover_embed,map_zero,mul_zero,add_zero]
      rfl
    rw [hp] at he
    obtain ⟨h₁,h₂⟩ := pair_unique he
    have hp₀ : C G.ξ * P j = 0 := embed_injective (h₂.symm.trans (map_zero _).symm)
    have hx := (mul_eq_zero.mp hp₀).resolve_right (P_shape j).1.ne_zero
    rw [hx,zero_mul,map_zero] at h₁
    exact (embed_ne_zero.mpr hg.2.1) h₁
  let j := d.L + l.i - d.a
  rw [ht,show exponentN d l = j+1 by unfold j;omega,scaled_power_pair,graph_one hq.1.ne] at he
  obtain ⟨hw,hp⟩ := pair_unique he
  have hp' := embed_injective hp
  have hx : G.ξ ≠ 0 := by
    intro hz
    rw [hz,C_0,zero_mul] at hp'
    exact hg.2.1 hp'
  have hi : l.i = d.a := by
    have hk := hg.2.2.2.1.pivot_grade.resolve_left hg.2.1
    rw [hp',natDegree_C_mul hx,P_degree,gradeBound] at hk
    by_contra h
    have h' := strict_loss hd (x := (l.i:ℤ)-d.a) (by omega)
    have he' : (j:ℤ) = d.L + (l.i:ℤ) - d.a := by unfold j;omega
    linarith
  have hl : j = d.L := by unfold j;omega
  rw [hl] at hp' hw
  rw [gapPoly,ite_eq_right (by omega)] at hw
  have hok := hg.1
  unfold Block.ok Size.m at hok
  exact ⟨ht,hi,by unfold Size.g;omega,hx,hp',hw⟩

end CriticalFeedback.Dilation
