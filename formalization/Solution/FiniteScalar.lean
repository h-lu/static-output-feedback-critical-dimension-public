module

public import Solution.CommonFactors

/-! # Polynomial part and all finite residues of the reduced scalar -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {J' a b : ℕ} {D : Nodes J'} {e : Grades} {l : Leading}
  {z v : Fin J' → ℝ} {U : Row} {c W₀ : RPoly} {w Z : RF} {β lam : ℝ}

theorem embed_grade (p : RPoly) : RGrade p.natDegree (embed p) :=
  ⟨p,grade_nat.mpr le_rfl,rfl⟩

theorem partials_mul (hz : Function.Injective z) (v : Fin J' → ℝ) (p : RPoly) :
    RGrade p.natDegree
      (partials z (fun i => v i * p.eval (z i)) - partials z v * embed p) := by
  have ht := (partials_grade z v).mul (embed_grade p)
  rw [mul_assoc] at ht
  have hm := (partials_grade z (fun i => v i * p.eval (z i))).mono
    (show (J':ℤ)-1 ≤ J'-1+(p.natDegree:ℤ) by omega)
  have h := hm.sub ht
  rw [← mul_sub] at h
  apply (remove_factors hz h ?_).mono (by omega)
  intro i
  simpa only [sub_self] using (partials_res hz (fun i => v i * p.eval (z i)) i).sub
    ((partials_res hz v i).mul (Val.poly _ p))

theorem primitive_grade {f : RF} {g : ℕ} (hu : Primitive U)
    (hmax : ∃ i, (U i).natDegree = g) (hbound : rowBound g U)
    (hf : ∀ j, RGrade b (f * embed (U j))) : RGrade (↑(b-g:ℕ)) f := by
  obtain ⟨Q,hQ⟩ := bezout_row hu
  choose T hT hF using fun j => RGrade.iff.mp (hf j)
  have he : embed (dot T Q) = f := by
    rw [map_dot,dot]
    simp only [Function.comp_apply,hF,mul_assoc,← mul_sum,← map_mul,← map_sum]
    change f * embed (dot U Q) = f
    rw [hQ,map_one,mul_one]
  obtain ⟨i,hi⟩ : ∃ i, (U i).natDegree = g ∧ U i ≠ 0 := by
    obtain ⟨i,hi⟩ := hmax
    by_cases hn : U i = 0
    · rw [hn,natDegree_zero] at hi
      have h : U ≠ 0 := fun h => one_ne_zero (α := RPoly) (by
        rw [← hQ,h];simp [dot])
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      exact ⟨j,(hbound j).antisymm (by omega),hj⟩
    exact ⟨i,hi,hn⟩
  refine ⟨_,?_,he⟩
  have h : dot T Q * U i = T i := embed_injective (by rw [map_mul,he,hF])
  by_cases hn : dot T Q = 0
  · exact .inl hn
  have ht := hT i
  rw [← h,natDegree_mul hn hi.2,hi.1] at ht
  exact grade_nat.mpr (Nat.le_sub_of_add_le ht)

theorem finite_scalar (hd : Valid a D) (he : e.ok a) (hc : common lam l.P e c U W₀)
    (hs : ScalarData a D lam l w Z β) :
    let p := Dpoly a lam l.h l.k
    let P := c * p * dilate lam⁻¹ p
    ∃ v : RPoly, v.natDegree ≤ e.s₀ ∧
      embed c * w = embed v + partials D.z (fun i => D.ξ i * D.z i * P.eval (D.z i)) := by
  intro p P
  let f := embed c * w
  let v := fun i => D.ξ i * D.z i * P.eval (D.z i)
  obtain ⟨_,_,hu,hb,⟨i,hi⟩,hv,_⟩ := hc
  have h (j : Fin 3) : RGrade (2*d a : ℕ) ((f - partials D.z v) * embed (U j)) := by
    obtain ⟨r,hr,hj⟩ := hs.2.2.1 j
    have h₀ : (fun i => resU D lam p l.P i j) = fun i => v i * (U j).eval (D.z i) := by
      funext k
      simp only [resU,v,P,hv,eval_mul,dilate,eval_comp,eval_C,eval_X,inv_mul_eq_div]
      ring
    change w * embed (V lam l.P j) = embed r + partials D.z (fun i => resU D lam p l.P i j) at hj
    rw [h₀,hv,map_mul] at hj
    rw [sub_mul,show f * embed (U j) = w * (embed c * embed (U j)) by unfold f;ring,
      hj,add_sub_assoc]
    apply RGrade.add ⟨r,grade_nat.mpr hr,rfl⟩
    have ht := hb j
    have := he.2.1
    exact (partials_mul hd.2.1 v (U j)).mono (by omega)
  have hx := primitive_grade hu ⟨i,rfl⟩ (fun j => (hb j).trans (by omega)) h
  obtain ⟨r,hr,hr'⟩ := RGrade.iff.mp hx
  refine ⟨r,hr.trans ?_,by rw [hr',sub_add_cancel]⟩
  unfold Grades.s₀
  have := he.2.1
  omega

end CriticalFeedback.Reflection
