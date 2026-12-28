module

public import Solution.BoundaryLimit

/-! # Linear control of the boundary test with the additional odd factor in type O -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {v : Values (layout d)} {ω : ℕ}

theorem even_match (hd : d.valid) (hm : d.moving) (he : d.e = 1)
    (hω : ω ≤ 1) (hp : matching (layout d) ω) :
    ((layout d).h-1+ω)%2 = 1 := by
  have ho : d.typeO := by
    rcases hm with ho|hm|hn
    · exact ho
    · have := hm.1;omega
    have := hn.1;omega
  have hh := (valid hd hm).h_pos
  have h := ho.2.2.2
  have hb := hd.2.1
  simp only [matching,jBase,layout_O ho,Size.D,Lists.h] at hp hh ⊢
  omega

theorem coeff_odd_bound (hd : d.valid) (hm : d.moving) (hu : isometry v.U)
    (hω : ω ≤ 1) (hp : matching (layout d) ω) (i : Fin (layout d).n) :
    |(v.U i).coeff ((layout d).h-1+ω)| ≤ normV v.S ^ lam d := by
  rw [lam_eq hd hm]
  rcases (show d.e = 0 ∨ d.e = 1 by have := hd.2.2.1;omega) with he|he
  · rw [he,pow_zero,← hu.norm i]
    exact coeff_le_norm _ _
  rw [he,pow_one]
  let k := (layout d).h-1+ω
  have hk : k%2=1 := even_match hd hm he hω hp
  have hh := (coeff_le_norm (v.S i) (k/2)).trans (coeffNorm_le_normV _ i)
  simp only [Values.S,part,Function.comp_apply,coeff_parity (show (1:ℕ) ≤ 1 by decide),
    show 2*(k/2)+1=k by omega] at hh
  exact hh

theorem tailProjection_bound (hd : d.valid) (hm : d.moving) (hu : isometry v.U)
    (hω : ω ≤ 1) {c : ℝ} (hc : ¬matching (layout d) ω → c = 0) :
    |c*tailProjection (layout d) ω v| ≤
      |c| * (layout d).n * (normV v.rows.C * normV v.S^lam d) := by
  by_cases hp : matching (layout d) ω
  · rw [abs_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_card_nsmul univ _ (normV v.rows.C * normV v.S^lam d) ?_).trans
      (by simp [nsmul_eq_mul])
    intro i _
    rw [abs_mul,mul_comm,tailColumn,ite_eq_left hp]
    exact mul_le_mul ((coeff_le_norm _ _).trans (coeffNorm_le_normV _ _))
      (coeff_odd_bound hd hm hu hω hp i) (abs_nonneg _) (normV_nonneg _)
  rw [hc hp,zero_mul,abs_zero,zero_mul,zero_mul]

theorem boundaryBound : BoundaryBound := by
  intro d hd hm
  have hs := valid hd hm
  have ho := jBase_odd hd hm
  obtain ⟨c₀,h₀,hz₀⟩ := tailRate_limit hs ho 0
  obtain ⟨c₁,h₁,hz₁⟩ := tailRate_limit hs ho 1
  let B := |c₀| * (layout d).n + |c₁| * (layout d).n
  have hb : 0 ≤ B := by unfold B;positivity
  refine ⟨B+1,by linarith,?_⟩
  intro γ z hz
  obtain ⟨q,x,h⟩ := hz.forms hd hm
  have hu : isometry z.v.U := h.values.1.isometry (fun i => (h.ready i).1)
  rw [h.boundary hd hm h₀ h₁,mul_assoc]
  apply (abs_add_le _ _).trans
  apply (add_le_add (tailProjection_bound hd hm hu (by decide) hz₀)
    (tailProjection_bound hd hm hu (by decide) hz₁)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (normV_nonneg _) (pow_nonneg (normV_nonneg _) _))

end CriticalFeedback.Dilation.Move

