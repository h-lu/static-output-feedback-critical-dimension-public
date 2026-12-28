module

public import Solution.ListCapacity

/-! # Last-row evaluation and the alternating dependence -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n : ℕ} (U Y Z : Vec n) (a : RPoly) (i : Fin n)

theorem applyV_comm : applyV U Y = applyV Y U := dotProduct_comm U Y

@[simp] theorem applyV_unitV : applyV U (unitV i) = U i := by
  simp [applyV,unitV]

theorem applyV_scaleV : applyV U (scaleV a Y) = a * applyV U Y := by
  simp only [applyV,scaleV,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scaleV_applyV : applyV (scaleV a U) Y = a * applyV U Y := by
  rw [applyV_comm,applyV_scaleV,applyV_comm Y]

theorem applyV_add : applyV U (Y+Z) = applyV U Y + applyV U Z := by
  simp only [applyV,Pi.add_apply,mul_add,sum_add_distrib]

theorem applyV_sub : applyV U (Y-Z) = applyV U Y - applyV U Z := by
  simp only [applyV,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem gradeV.apply {t u : ℤ} {U Y : Vec n} (h : gradeV t U) (g : gradeV u Y) :
    grade (t+u) (applyV U Y) :=
  grade.sum _ _ fun i _ => (h i).mul (g i)

theorem updateDet (M : Form n) :
    (M.updateRow i Y).det = (Y ᵥ* M.adjugate) i := by
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,mulVec_transpose]

theorem updateDet_sum (M : Form n) :
    (M.updateRow i Y).det = ∑ j, (M.updateRow i (unitV j)).det * Y j := by
  have h (j : Fin n) : (M.updateRow i (unitV j)).det = M.adjugate j i := by
    rw [updateDet,vecMul,dotProduct]
    simp [unitV]
  simp_rw [h]
  rw [updateDet,vecMul,dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem alternating_dependence (M : Form n) :
    M.det * applyV U Z = ∑ j, (M.updateRow j Z).det * applyV U (M j) := by
  simp_rw [updateDet]
  change _ = (Z ᵥ* M.adjugate) ⬝ᵥ (fun i => applyV U (M i))
  rw [show (fun i => applyV U (M i)) = M *ᵥ U from funext fun i => applyV_comm U (M i),
    dotProduct_mulVec,vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one,smul_dotProduct,
    smul_eq_mul]
  exact congrArg (M.det * ·) (applyV_comm U Z)

variable {k l o : ℕ} {q : ℝ} {H : Generators n}

theorem baseMat_last (i : Fin n) (hi : i.val = k+l) :
    baseMat k l o q H Y i = Y := by
  simp [baseMat,of_row,hi]

theorem baseMat_F (i : Fin n) (hi : i.val < k) :
    baseMat k l o q H Y i = step q H.F (i.val+o) := by
  simp [baseMat,of_row,hi]

theorem baseMat_G (i : Fin n) (hi : k ≤ i.val) (hi' : i.val < k+l) :
    baseMat k l o q H Y i = step q H.G (i.val-k+o) := by
  simp [baseMat,of_row,not_lt.mpr hi,hi']

theorem base_update (hn : n = k+l+1) (i : Fin n) (hi : i.val = k+l) :
    (baseMat k l o q H Y).updateRow i Z = baseMat k l o q H Z := by
  ext j u : 1
  rw [updateRow_apply]
  split
  · subst j
    rw [baseMat_last Z i hi]
  · simp only [baseMat,of_apply]
    split
    · rfl
    · simp only [ite_eq_left (by omega : j.val < k+l)]

theorem base_expansion (hn : n = k+l+1) :
    (baseMat k l o q H Y).det = ∑ j, (baseMat k l o q H (unitV j)).det * Y j := by
  let i : Fin n := ⟨k+l,by omega⟩
  have he := updateDet_sum Y i (baseMat k l o q H Y)
  simp_rw [base_update _ _ hn i rfl] at he
  exact he

end CriticalFeedback.Dilation
