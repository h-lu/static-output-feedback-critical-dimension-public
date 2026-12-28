module

public import Solution.ResidueWitness

/-! # The primitive polynomial row on the locus of zero normal -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a b : ℕ} {P f g : Row}

theorem row_factor (he : cross f g = 0) :
    ∃ (U : Row) (h k : RPoly), f = scaleV h U ∧ g = scaleV k U := by
  by_cases hf : f = 0
  · exact ⟨g,0,1,by simp [hf],by simp⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨r,h,k,hr,hc,hs,ht⟩ := coprime_factor (g := g i) (show f i ≠ 0 from hi)
  have hn : h ≠ 0 := right_ne_zero_of_mul (hs.symm.trans_ne hi)
  have hw (j : Fin 3) : h*g j = k*f j := by
    have hm := cross_entry f g (i := i) (j := j) he
    rw [hs,ht,mul_assoc,mul_assoc] at hm
    exact mul_left_cancel₀ hr hm
  choose U hu using fun j => hc.dvd_of_dvd_mul_left (show h ∣ k*f j from ⟨g j,(hw j).symm⟩)
  refine ⟨U,h,k,funext hu,funext fun j => mul_left_cancel₀ hn ?_⟩
  rw [hw,hu,scaleV,mul_left_comm]

theorem primitive_factor (hp : P ≠ 0) :
    ∃ (U : Row) (q : RPoly), q ≠ 0 ∧ Primitive U ∧ P = scaleV q U := by
  classical
  let q := univ.gcd P
  have hn : q ≠ 0 := fun h => hp (funext fun i => Finset.gcd_eq_zero_iff.mp h i (mem_univ i))
  choose U hu using fun i => (show q ∣ P i from gcd_dvd (mem_univ i))
  refine ⟨U,q,hn,fun g hg => ?_,funext hu⟩
  apply isUnit_of_dvd_one
  rw [← mul_dvd_mul_iff_left hn,mul_one]
  exact Finset.dvd_gcd fun j _ => by rw [hu];exact mul_dvd_mul_left _ (hg j)

theorem pair_triple (hp : PairFrame a f g) {h k : RPoly}
    (hf : f = scaleV h P) (hg : g = scaleV k P) :
    Triple (P 0) (P 1) (P 2) ∧ (h ≠ 0 ∨ k ≠ 0) := by
  have he : ∀ v, applyV f (constV v) = 0 → applyV g (constV v) = 0 → v = 0 := hp.2.2
  rw [hf,hg] at he
  simp only [scaleV_applyV] at he
  constructor
  · rw [triple_iff]
    intro v hv
    change applyV _ _ = 0 at hv
    exact he v (by rw [hv,mul_zero]) (by rw [hv,mul_zero])
  by_contra! hn
  exact one_ne_zero (he 1 (by rw [hn.1,zero_mul]) (by rw [hn.2,zero_mul]))

theorem triple_degree (ht : Triple (P 0) (P 1) (P 2)) (hb : rowBound b P) : 2 ≤ b := by
  have hf : Frame (coefficients b P) := by
    rw [frame_iff_triple (by omega)]
    simpa only [col_coefficients P (gradeV_nat.mpr hb)] using ht
  have hh := (coefficients b P).rank_le_height
  change (coefficients b P).rank = 3 at hf
  omega

theorem leading_of_pair {Y : Three a} (hp : PairFrame a (F a Y) (G a Y))
    (he : cross (F a Y) (G a Y) = 0) : ∃ e, represents a Y e := by
  obtain ⟨U,h,k,hf,hg⟩ := row_factor he
  obtain ⟨P,q,hq,hp',hu⟩ := primitive_factor (triple_ne (pair_triple hp hf hg).1)
  have hF : F a Y = scaleV (h*q) P := by rw [hf,hu];funext j;exact (mul_assoc ..).symm
  have hG : G a Y = scaleV (k*q) P := by rw [hg,hu];funext j;exact (mul_assoc ..).symm
  obtain ⟨ht,hn⟩ := pair_triple hp hF hG
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (P i).natDegree) univ_nonempty
  let b := (P j).natDegree
  have hb : rowBound b P := fun i => hj i (mem_univ i)
  have hd (u : RPoly) (hh : rowBound (d a) (scaleV u P)) (hn : u ≠ 0) :
      u.natDegree + b ≤ d a := (natDegree_mul hn (triple_entry ht j)).symm.le.trans (hh j)
  have hf' := hd (h*q) (hF ▸ hp.1)
  have hg' := hd (k*q) (hG ▸ hp.2.1)
  have hbd : b ≤ d a := hn.elim (fun h => (Nat.le_add_left _ _).trans (hf' h))
    (fun h => (Nat.le_add_left _ _).trans (hg' h))
  have hu' {u : RPoly} (h : u ≠ 0 → u.natDegree + b ≤ d a) : u.natDegree ≤ d a-b := by
    by_cases hs : u = 0
    · simp [hs]
    exact Nat.le_sub_of_add_le (h hs)
  exact ⟨⟨b,d a-b,P,h*q,k*q⟩,⟨triple_degree ht hb,Nat.add_sub_of_le hbd,hb,
    ⟨j,rfl⟩,hp',ht,hu' hf',hu' hg',hn⟩,congrFun hF,congrFun hG⟩

end CriticalFeedback.Reflection
