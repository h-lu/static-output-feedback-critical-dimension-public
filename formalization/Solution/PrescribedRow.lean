module

public import Solution.BackwardLimits

/-! # Grades with a prescribed coefficient row in the last slot -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {n k l a b : ℕ} {H : Generators n} {q : ℝ} {Y Z : Vec n}

@[expose] def coeffRow (Y : Vec n) (k : ℕ) := scaleV (X^k) (constV (vCoeff Y k))

theorem base_scale (hn : n = k+l+1) (p : RPoly) {o : ℕ} :
    (baseMat k l o q H (scaleV p Y)).det = p * (baseMat k l o q H Y).det := by
  rw [base_expansion _ hn,base_expansion Y hn,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem del_scale (hn : n = k+l+2) (p : RPoly) :
    (delMat k l q H Y (scaleV p Z)).det = p * (delMat k l q H Y Z).det := by
  rw [del_eval _ _ hn,del_eval Y Z hn,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coeffRow_dil (q : ℝ) (Y : Vec n) (k : ℕ) :
    dil q (coeffRow Y k) = scaleV (C (q^k)) (coeffRow Y k) := by
  funext i
  change dilHom q (X^k*C ((Y i).coeff k)) = C _*(X^k*C ((Y i).coeff k))
  rw [map_mul,map_pow,dilHom_X,dilHom_C,mul_pow,← map_pow,mul_assoc]

theorem advance_base (q : ℝ) (H : Generators n) (Y : Vec n) :
    advance q (tags k l (fun _ => some false)) (baseMat k l 0 q H Y) =
      baseMat k l 0 q (nextG q H) (dil q Y) := by
  ext i j : 1
  simp only [advance,tags,of_apply,baseMat,nextG]
  split_ifs <;> simp_all [dilHom_step,step_dil]
  rfl

theorem leading_prescribed (q : ℝ) (hn : n = k+l+1) (hf : gradeV a H.F) (hg : gradeV b H.G)
    {d : ℕ} (hd : spanGrade a b k (l+1) = d) :
    q^b * (baseMat k l 0 q (nextG q H) (coeffRow H.G b)).det.coeff d =
      q^((l+1)*b-(l+1).choose 2) * (baseMat k l 0 q H (coeffRow H.G b)).det.coeff d := by
  subst n
  let t := tags (n := k+l+1) k l (fun _ => some false)
  have he : ∀ i, tagged a b H (t i) (baseMat k l 0 q H (coeffRow H.G b) i) := by
    intro i
    by_cases hi : i.val < k
    · rw [baseMat_F _ i hi];simp only [t,tags,ite_eq_left hi];exact indexedRow.step hf q _
    by_cases hj : i.val < k+l
    · rw [baseMat_G _ i (by omega) hj];simp only [t,tags,ite_eq_right hi,ite_eq_left hj]
      exact indexedRow.step hg q _
    rw [baseMat_last _ i (by omega)]
    simp only [t,tags,ite_eq_right hi,ite_eq_right hj]
    exact indexedRow.single _ _ le_rfl
  have ht := advance_leading q (t := t) (k := k) (l := l+1)
    (by rw [show t = _ from rfl,tag_count];simp) (tag_count _ _ _ false) he hd
  unfold t at ht
  rw [advance_base,coeffRow_dil,base_scale rfl,coeff_C_mul] at ht
  exact ht

theorem delForm.high_input {r : ℕ} {z : ℝ} (hn : n = k+l+2)
    (hf : gradeV a H.F) (hg : gradeV b H.G) (hr : r ≤ k) :
    X^r ∣ test (delForm k l q H z) H.F (constV (vCoeff H.G b)) ∧
      grade (spanGrade a b (k+1) (l+1) - b - ν k l)
        (test (delForm k l q H z) H.F (constV (vCoeff H.G b))) := by
  let V := constV (vCoeff H.G b)
  have hF : indexedRow a H.F H.F := by simpa only [step_zero] using indexedRow.step hf q 0
  have he := delForm.test_eq (c := z) (q := q) H.F V hn hf hg
  constructor
  · have hd : X^(ν (k+1) l) ∣ (delMat k l q H H.F V).det :=
      (del_bounds hn q hf hg (p := some true) (r := none) (Y := H.F) (Z := V)
        hF (grade_constV _)).1
    apply (mul_dvd_mul_iff_left (pow_ne_zero (ν k l) (X_ne_zero (R := ℝ)))).mp
    rw [he,← pow_add]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by rw [ν_left];omega : ν k l+r ≤ ν (k+1) l)).trans hd) _
  · have hh : grade (spanGrade a b (k+1) (l+1)) (delMat k l q H H.F (scaleV (X^b) V)).det :=
      (del_bounds hn q hf hg (p := some true) (r := some false) (Y := H.F)
        (Z := scaleV (X^b) V) hF (indexedRow.single _ _ le_rfl)).2
    rw [del_scale hn] at hh
    exact grade.strip (by rw [he];exact hh.strip.scale _)

end CriticalFeedback.Dilation
