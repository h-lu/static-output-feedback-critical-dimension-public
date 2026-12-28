module

public import Solution.PairLimit
public import Solution.TwoPoleLists

/-! # A nonvanishing residue among the prescribed simple poles -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a J : ℕ} {e : Leading} {lam : ℝ}

theorem dil_degree (lam : ℝ) (f : RPoly) : (dilate lam f).natDegree ≤ f.natDegree :=
  grade_nat.mp ((grade_nat.mpr (le_refl _)).dilHom _)

theorem dil_ne (hl : lam ≠ 0) {f : RPoly} (hf : f ≠ 0) : dilate lam f ≠ 0 := by
  intro h
  apply hf
  rw [← dilHom_inv hl f,show dilHom lam f = 0 from h,map_zero]

theorem Leading.ok.D_bound (he : e.ok a) (ha : 1 ≤ a) (lam : ℝ) :
    (Dpoly a lam e.h e.k).natDegree ≤ r a + 1 + e.ℓ := by
  obtain ⟨_,_,_,_,_,_,hh,hk,_⟩ := he
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
  · exact Nat.add_le_add ((A_degree_le ha).trans (by omega)) ((dil_degree _ _).trans hh)
  exact Nat.add_le_add (B_degree ha).le ((dil_degree _ _).trans hk)

theorem Leading.ok.Y_bound (he : e.ok a) (ha : 1 ≤ a) (lam : ℝ) :
    (Ypoly a lam e.h e.k).natDegree ≤ r a + e.ℓ := by
  obtain ⟨_,_,_,_,_,_,hh,hk,_⟩ := he
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
  · exact Nat.add_le_add ((Q_degree ha).le.trans (Nat.sub_le _ _)) ((dil_degree _ _).trans hh)
  exact Nat.add_le_add (E_degree ha).le ((dil_degree _ _).trans hk)

theorem residueWitness : ResidueWitness := by
  intro a J D lam e ha hd hl hq he
  obtain ⟨hp,_,hv,_,hV,_⟩ := pairLimit a lam e ha hl hq he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let p := Dpoly a lam e.h e.k
  let g := p * dilate lam⁻¹ p * V lam e.P j
  have hne : g ≠ 0 := mul_ne_zero (mul_ne_zero hp (dil_ne (inv_ne_zero hl.ne) hp)) hj
  have hb : g.natDegree < J := by
    have ht : p.natDegree ≤ r a+1+e.ℓ := he.D_bound ha lam
    refine natDegree_mul_le.trans_lt ((Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add ht ((dil_degree _ _).trans ht))) (hV j)).trans_lt ?_)
    have := hd.1
    have := he.2.1
    have := he.1
    unfold r
    omega
  have hr : ∃ i, g.eval (D.z i) ≠ 0 := by
    by_contra! h
    have ht := natDegree_le_of_dvd (factors_dvd hd.2.1 h) hne
    rw [factors_degree] at ht
    exact hb.not_ge ht
  obtain ⟨i,hi⟩ := hr
  refine ⟨i,j,?_⟩
  rw [show g = _ from rfl,eval_mul,eval_mul,dilate,eval_comp,eval_mul,eval_C,eval_X,
    inv_mul_eq_div] at hi
  rw [resU,mul_assoc (D.ξ i * D.z i),mul_assoc (D.ξ i * D.z i)]
  exact mul_ne_zero (mul_ne_zero (hd.2.2 i).2 (hd.pos i).ne') hi

end CriticalFeedback.Reflection
