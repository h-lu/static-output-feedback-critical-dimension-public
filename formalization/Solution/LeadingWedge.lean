module

public import Solution.LeadingColumns

/-! # Passing the top coefficient of the exterior identity through the actual frames -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k l : ℕ} {U : Vec n} {A : Form n}

@[expose] def topForm (A : Form n) (k : ℕ) := A.map (fun p => C (p.coeff k))

theorem mlim.coeff {M : ℕ → Form n} (h : mlim k M A) (j : ℕ) :
    mlim 0 (fun i => topForm (M i) j) (topForm A j) :=
  fun a b => (CoeffTendsto.scalar ((h a b).coeffs j)).in_grade
    (Eventually.of_forall fun _ => (natDegree_C _).le)

theorem wedgeZero.top_shift {q : ℝ} (h : wedgeZero (dil q U) A) (hq : q ≠ 0)
    (hu : gradeV k U) (ha : gradeM l A) :
    wedgeZero (constV (vCoeff U k)) (topForm A l) := by
  intro i j r
  have hp (a b c : Fin n) : (dil q U a * A b c).coeff (k+l) =
      q^k * (U a).coeff k * (A b c).coeff l := by
    change (dilHom q (U a) * A b c).coeff _ = _
    rw [coeff_mul_add_eq_of_natDegree_le (grade_nat.mp ((hu a).dilHom q)) (grade_nat.mp (ha b c)),
      coeff_dilHom]
  have he := congrArg (fun p : RPoly => p.coeff (k+l)) (h i j r)
  rw [coeff_add,coeff_sub,hp,hp,hp,coeff_zero] at he
  simp only [constV,vCoeff,Function.comp_apply,topForm,Matrix.map_apply,← map_mul,← map_sub,← map_add]
  apply (C_eq_zero (R := ℝ)).mpr
  apply mul_left_cancel₀ (pow_ne_zero k hq)
  linear_combination he

theorem topForm_scaled (A : Form n) (c : ℝ) (k π : ℕ) (hp : π ≤ 1) :
    topForm (scaleM (C c) (mpart π A)) k = scaleM (C c) (topForm A (2*k+π)) := by
  ext i j : 1
  change C ((C c * parity π (A i j)).coeff k) = C c * C _
  rw [coeff_C_mul,coeff_parity hp,map_mul]

theorem wedgeZero.test_kernel (h : wedgeZero U A) (hu : U ≠ 0) {Y Z : Vec n}
    (hy : applyV U Y = 0) (hz : applyV U Z = 0) : test A Y Z = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  apply mul_left_cancel₀ (show U i ≠ 0 from hi)
  have he (j : Fin n) : U i * insertV A Y j = U j * insertV A Y i := by
    have ht := h.contract Y i j
    rw [hy,zero_mul,eq_comm,sub_eq_zero] at ht
    exact ht
  rw [test,mul_zero,← mul_zero (insertV A Y i),← hz,applyV,applyV,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,he,mul_comm (U j),mul_assoc]

namespace Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)}

theorem second.rho_wedge (h : second d γ false z) (hd : d.valid) (ho : equalOdd d) :
    wedgeZero (rho d z) (leadingForm d z) := by
  obtain ⟨q,x,hx⟩ := h.forms hd (.inl ho.1)
  have hs := valid hd (.inl ho.1)
  obtain ⟨_,_,hl,_,_,hw,_⟩ := ho.dims hd
  have he : 2*(ell d-1)+(1-lam d) = (layout d).w₀ := by omega
  rw [rho_eq hd ho]
  apply (hx.smallW.coeff (ell d-1)).wedge (hx.values.1.coeff (layout d).h)
  intro i
  rw [topForm_scaled _ _ _ _ (by omega),he]
  have hq := hx.valid i
  have hg := (hx.sample i).form_grades hs hq
  have ht := (deletionIdentity _ _ _ hs hq (hx.sample i)).2.2.1
  exact (ht.top_shift hq.ne ((hx.sample i).Ugrade hs) hg.2).scale _

end Move
end CriticalFeedback.Dilation

