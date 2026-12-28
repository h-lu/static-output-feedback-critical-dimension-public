module

public import Solution.ListGrades
public import Solution.CoefficientLimits
public import Support.GraphPlane

/-! # A nonzero stacked minor from evaluation at the dilation center -/

public section
noncomputable section
open Finset Matrix Polynomial
namespace CriticalFeedback.Dilation

variable {q c ε : ℝ} {n N m : ℕ} {d : Size}

theorem validQ.powers (h : validQ q) : Function.Injective (fun i : ℕ => q^i) := by
  intro i j he
  have ha : |q| ≠ 1 := by rw [abs_of_neg h.1];exact fun e => h.2 (by linarith)
  apply pow_right_injective₀ (abs_pos.mpr h.1.ne) ha
  simp only [← abs_pow,he]

@[expose] def diagCoeff (q ε : ℝ) (i : ℕ) := ε^i * ∏ j ∈ range i, (q^(i-j)-1)

theorem diagCoeff_ne (hq : validQ q) (hε : ε ≠ 0) (i : ℕ) : diagCoeff q ε i ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ hε) (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_)
  rw [mem_range] at hj
  exact fun he => (show i-j ≠ 0 by omega) (hq.powers (he.trans (pow_zero q).symm))

theorem entry_eval (q c ε : ℝ) (f : RPoly) (hf : f.natDegree ≤ n) (i : Fin (n+1)) :
    (entry q c ε i.val f).eval c =
      diagCoeff q ε i.val * (f.comp (X-C (-c))).coeff i.val := by
  rw [entry_expansion q c ε f hf,eval_finsetSum,sum_eq_single_of_mem _ (mem_range.mpr i.isLt)]
  · rw [differenceRule q c ε _ _ le_rfl,tsub_self,pow_zero,mul_one,eval_mul,eval_C,eval_C]
    rfl
  intro j _ hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [entry_high q c ε _ _ h,zero_mul,eval_zero]
  rw [differenceRule q c ε _ _ h.le,eval_mul,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_C,
    sub_self,zero_pow (by omega),mul_zero,zero_mul]

theorem entry_over (q c ε : ℝ) (f : RPoly) (hf : f.natDegree < n) :
    entry q c ε n f = 0 := by
  rw [entry_expansion q c ε f le_rfl]
  exact sum_eq_zero fun i hi => by
    rw [mem_range] at hi
    rw [entry_high q c ε n i (by omega),zero_mul]

theorem coeffs_of_eval (hq : validQ q) (hε : ε ≠ 0) (F : Vec m) (hf : gradeV n F)
    (v : Fin m → ℝ) (hv : ∀ i : Fin (n+1), ∑ j, (entry q c ε i.val (F j)).eval c * v j = 0) :
    coefficients n F *ᵥ v = 0 := by
  let Z := fun j => (F j).comp (X-C (-c))
  have ha := translate_ker (coefficients n F) v (-c) Z
    (fun j => by rw [col_coefficients F hf])
  apply ha.2.mp
  funext i
  have he := hv i
  simp only [fun j => entry_eval q c ε (F j) (gradeV_nat.mp hf j) i,mul_assoc,← mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (diagCoeff_ne hq hε _)

theorem eval_frame (hd : d.valid) (hq : validQ q) (hε : ε ≠ 0) (c : ℝ)
    (H : Generators d.m) (hh : paired d.D d.dG H) :
    Frame ((fullStack d.N q c ε H).map (evalRingHom c)) := by
  have hd' := (dimensions d hd).2.1
  let A (F : Vec d.m) : Mat ℝ d.N d.m :=
    Matrix.of fun i j => (entry q c ε i.val (F j)).eval c
  rw [frame_split _ (A H.F) (A H.G) finSumFinEquiv
    (by intro i j; simp only [fullStack,stack,Matrix.map_apply,submatrix_apply,Equiv.symm_apply_apply];rfl) (by intro i j; simp only [fullStack,stack,Matrix.map_apply,submatrix_apply,Equiv.symm_apply_apply];rfl)]
  intro v hv hw
  refine (frame_split_stack _ _).mp hh.2.2 v
    (coeffs_of_eval (c := c) hq hε H.F hh.1 v fun i => ?_)
    (coeffs_of_eval (c := c) hq hε H.G hh.2.1 v fun i => ?_)
  · exact congrFun hv ⟨i.val,by omega⟩
  · exact congrFun hw ⟨i.val,by omega⟩

theorem blade_ne_of_eval {A : Mat RPoly N m} (hf : Frame (A.map (evalRingHom c))) :
    ∃ r, blade A r ≠ 0 := by
  obtain ⟨r,hr⟩ := hf.minor_ne_zero
  refine ⟨r,fun h => hr ?_⟩
  change ((A.submatrix r id).map (evalRingHom c)).det = 0
  rw [det_map_ring,show (A.submatrix r id).det = 0 from h,map_zero]

theorem embed_blade (A : Mat RPoly N m) (r : Fin m → Fin N) :
    embed (blade A r) = ((A.map embed).submatrix r id).det :=
  (det_map_ring embed (A.submatrix r id)).symm

theorem frame_of_blade {A : Mat RPoly N m} {r} (hr : blade A r ≠ 0) :
    Frame (A.map embed) :=
  frame_of_submatrix (r := r) (by rw [← embed_blade];exact embed_ne_zero.mpr hr)

end CriticalFeedback.Dilation
