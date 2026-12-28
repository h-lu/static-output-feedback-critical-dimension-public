module

public import Solution.OverlapFrame

/-! # Distinct exponents of the maximal minors of the rank example -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {n d : ℕ}

@[expose] def rawU (s : Lists) (q : ℝ) (H : Generators s.n) : Vec s.n :=
  fun i => common s q H (unitV i)

@[expose] def rowWeight (s : Lists) (i r : Fin s.n) :=
  if r.val < s.f then 0 else if r.val < s.f+s.g then s.f else i.val

theorem sum_rowWeight (s : Lists) (i : Fin s.n) :
    ∑ r, rowWeight s i r = s.g*s.f + i.val := by
  let f : Fin (s.f+s.g+1) → ℕ := fun r =>
    if r.val < s.f then 0 else if r.val < s.f+s.g then s.f else i.val
  change ∑ r, f r = _
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_add]
  simp [f]

theorem overlap_entry (q : ℝ) (i r j : Fin s.n) :
    X^(rowWeight s i r) * baseMat s.f s.g 0 q (overlap s) (unitV i) r j =
      X^j.val * C (sampleBlock s q i r j) := by
  simp only [baseMat,of_apply,overlap,sampleBlock,rowWeight,Nat.add_zero,step,dil,Function.comp_apply]
  split
  · split
    · simp only [dilate,pow_comp,X_comp,pow_zero,one_mul,
        mul_pow,map_pow]
      exact mul_comm _ _
    · simp [dilate]
  split
  · split
    next hj =>
      simp only [dilate,pow_comp,X_comp,mul_pow,map_pow]
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hj,mul_comm]
    · simp [dilate]
  unfold unitV
  split
  · subst j;simp
  · simp

theorem overlap_minor (q : ℝ) (i : Fin s.n) :
    X^(s.g*s.f+i.val) * rawU s q (overlap s) i =
      X^(∑ j : Fin s.n, j.val) * C (sampleBlock s q i).det := by
  let M := baseMat s.f s.g 0 q (overlap s) (unitV i)
  let N := (sampleBlock s q i).map C
  have he : (Matrix.of fun r j => X^(rowWeight s i r) * M r j) =
      Matrix.of fun r j => X^j.val * N r j := Matrix.ext (overlap_entry q i)
  have hd := congrArg Matrix.det he
  rw [det_mul_column,det_mul_row,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_rowWeight] at hd
  unfold N at hd
  rw [det_map_ring] at hd
  exact hd

theorem overlap_independent (hq : validQ q) (v : Fin s.n → ℝ)
    (hv : applyV (rawU s q (overlap s)) (constV v) = 0) : v = 0 := by
  let U := rawU s q (overlap s)
  let z (i : Fin s.n) := (sampleBlock s q i).det
  have he (i : Fin s.n) : X^(s.g*s.f+s.n) * (U i * C (v i)) =
      X^(∑ j : Fin s.n, j.val) * (C (z i*v i) * X^(s.n-i.val)) := by
    have hi : X^(s.g*s.f+i.val) * U i =
        X^(∑ j : Fin s.n, j.val) * C (z i) := overlap_minor q i
    rw [show s.g*s.f+s.n = (s.n-i.val)+(s.g*s.f+i.val) by omega,pow_add,map_mul]
    linear_combination X^(s.n-i.val) * C (v i) * hi
  have hz : ∑ i, C (z i*v i) * X^(s.n-i.val) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (∑ j : Fin s.n, j.val) (X_ne_zero (R := ℝ)))
    rw [mul_sum,mul_zero]
    simp_rw [← he]
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ hv
  funext j
  have hj := congrArg (fun f : RPoly => f.coeff (s.n-j.val)) hz
  rw [finsetSum_coeff,sum_eq_single j,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_zero] at hj
  · exact (mul_eq_zero.mp hj).resolve_left (block_det_ne hq j)
  · intro i _ hi
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
  · simp

theorem coefficient_kernel {F : Vec n} (hf : gradeV d F) (v : Fin n → ℝ) :
    coefficients d F *ᵥ v = 0 ↔ applyV F (constV v) = 0 := by
  rw [combination_zero,applyV_comm,applyV]
  simp only [col_coefficients F hf,constV,Function.comp_apply]

theorem coefficient_frame {F : Vec n} (hf : gradeV d F) :
    Frame (coefficients d F) ↔ ∀ v, applyV F (constV v) = 0 → v = 0 := by
  rw [frame_iff_injective]
  change Function.Injective (coefficients d F).toLin' ↔ _
  rw [injective_iff_map_eq_zero]
  simp only [toLin'_apply,coefficient_kernel hf]

theorem rawU_grade (hs : s.valid) {H : Generators s.n}
    (hf : gradeV s.dF H.F) (hg : gradeV s.dG H.G) :
    gradeV (s.h+s.pow:ℕ) (rawU s q H) := by
  intro i
  rw [Nat.cast_add,← hs.span]
  exact (common_bounds _ hf hg (grade_unitV i)).2

theorem overlap_frame (hs : s.valid) (hq : validQ q) :
    Frame (coefficients (s.h+s.pow) (rawU s q (overlap s))) :=
  (coefficient_frame (rawU_grade hs (overlap_grades hs).1 (overlap_grades hs).2)).mpr
    (overlap_independent hq)

end CriticalFeedback.Dilation
