module

public import Solution.ComplementPrefix

/-! # The real complementary columns and their two weighted polynomial rows -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {N m p D E k l : ℕ} {q : ℝ} {d : Size}

theorem real_complement (hn : m+p=N) {A : Mat ℝ N m} (ha : Frame A) :
    ∃ Z : Mat ℝ N p, Frame Z ∧ spanCols Z = LinearMap.ker Aᵀ.toLin' ∧ Aᵀ*Z = 0 := by
  let W : Planes ℝ p N := ⟨LinearMap.ker Aᵀ.toLin',by rw [ker_dim ha];omega⟩
  obtain ⟨Z,hz,he⟩ := orthFrame_exists W
  refine ⟨Z,orthFrame_frame hz,he,?_⟩
  ext i j
  exact congrFun (show Aᵀ *ᵥ Z.col j = 0 from
    LinearMap.mem_ker.mp (show Z.col j ∈ W.val by rw [← he];exact col_mem_spanCols Z j)) i

theorem paired_columns (A : Mat ℝ (D+1) p) (B : Mat ℝ (E+1) p) (h : Frame (stack A B)) :
    paired D E ⟨column A,column B⟩ := by
  refine ⟨gradeV_nat.mpr (col_degree A),gradeV_nat.mpr (col_degree B),?_⟩
  have he {k : ℕ} (M : Mat ℝ (k+1) p) : coefficients k (column M) = M :=
    Matrix.ext fun i j => coeff_column M j i
  simpa only [he] using h

theorem weighted_frame {Z : Mat ℝ (D+1+(E+1)) p} (hz : Frame Z) (hq : validQ q) :
    paired E D (weightedRows D E q Z) := by
  let A := Matrix.of fun (i : Fin (D+1)) j => lagrange D q i*Z (Fin.castAdd (E+1) i) j
  let B := Matrix.of fun (i : Fin (E+1)) j => lagrange E q i*Z (Fin.natAdd (D+1) i) j
  suffices Frame (stack A B) from (paired_columns A B this).interchange
  let z := Fin.append (lagrange D q) (lagrange E q)
  have hn (i) : z i ≠ 0 := by
    refine Fin.addCases ?_ ?_ i
    · intro j;unfold z;rw [Fin.append_left];exact lagrange_ne hq _
    intro j;unfold z;rw [Fin.append_right];exact lagrange_ne hq _
  have he : stack A B = Matrix.of fun i j => Z i j*z i := by
    ext i j
    refine Fin.addCases ?_ ?_ i
    · intro t;simp [A,z,mul_comm]
    intro t;simp [B,z,mul_comm]
  rw [he]
  exact scaled_frame hz z hn

theorem old_grade (hd : d.valid) {H : Generators d.m} (hh : paired d.D d.dG H)
    (q : ℝ) (hk : k+l=d.m) :
    grade (gradeBound d ((k:ℤ)-d.a) 0) (prefixPoly k l q 0 H) := by
  have he := list_grade hd q 0 1 H hh.1 hh.2.1 Fin.val Fin.val hk
  have hz : excess k l Fin.val Fin.val = 0 := by
    unfold excess ν
    rw [← Nat.cast_sum,sum_fin_val,sum_fin_val]
    omega
  rw [hz] at he
  rw [prefix_eq q 0 H hk]
  exact he.scale _

theorem old_grades (hd : d.valid) (hn : d.typeN) {H : Generators d.m}
    (hh : paired d.D d.dG H) (q : ℝ) :
    (prefixPoly (d.a+1) d.g q 0 H).natDegree ≤ d.L-1 ∧
    (prefixPoly d.a (d.g+1) q 0 H).natDegree ≤ d.L := by
  have hl := (dimensions d hd).2.2.1
  have he := old_grade hd hh q (by omega : d.a+1+d.g=d.m)
  have hw := old_grade hd hh q (by omega : d.a+(d.g+1)=d.m)
  simp only [gradeBound,hn.1,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_sub_cancel_left,
    sub_self,add_zero,one_pow,mul_one,sub_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    at he hw
  exact ⟨grade_nat.mp (he.mono (by omega)),grade_nat.mp (hw.mono (by omega))⟩

end CriticalFeedback.Dilation.Move
