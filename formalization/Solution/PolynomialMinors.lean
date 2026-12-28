module

public import Solution.ResponseResidues

/-! # The maximal minors are polynomials in the prescribed grade -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (grade_nat RGrade)
variable {a J : ℕ} {D : Nodes J} {lam s : ℝ}

theorem combined_grade (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0) (s : ℝ)
    (Y : Three a) {P Q : RPoly} (hp : P.natDegree ≤ r a+1) (hq : Q.natDegree ≤ r a+1) :
    let R := rowsOn a D lam s Y
    RGrade (2*(J:ℤ)+n a) (embed (bothProduct D lam) *
      (embed P * response lam R 0 + embed Q * response lam R 1)) := by
  dsimp only
  have h (k : Fin 2) := clears_iff.mp (response_clear ha hd hl s Y k)
  have he {p : RPoly} (ht : p.natDegree ≤ r a+1) : RGrade (↑(r a+1:ℕ)) (embed p) :=
    ⟨_,grade_nat.mpr ht,rfl⟩
  rw [mul_add,mul_left_comm _ (embed P),mul_left_comm _ (embed Q)]
  exact (((he hp).mul (h 0)).add ((he hq).mul (h 1))).mono (by rw [(sizes ha).2.1];omega)

theorem determinant_poly (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0)
    (hs : (system a D lam s).det ≠ 0) (Y : Three a) :
    ∃ f : RPoly, f.natDegree ≤ n a ∧ ratDet (matrix a D lam s) Y = embed f := by
  have hg := combined_grade ha hd hl s Y
    ((A_degree_le ha).trans (show r a-1 ≤ r a+1 by omega)) (B_degree ha).le
  have hr := remove_both hd hl hg (fun i => by
    simpa only [mul_comm ((B a).eval (D.z i)) ((A a).eval (D.z i)),sub_self,zero_mul] using
      combined_first hd hl hs Y i (A a) (B a)) (fun i => by
    simpa only [mul_comm ((B a).eval (D.z i/lam)) ((A a).eval (D.z i/lam)),sub_self,zero_mul] using
      combined_second hd hl s Y i (A a) (B a))
  obtain ⟨f,hf,he⟩ := RGrade.iff.mp (hr.mono (show 2*(J:ℤ)+n a-2*J ≤ n a by omega))
  exact ⟨f,hf,(determinant_eq hl.ne D s Y).trans he.symm⟩

theorem polynomialMinors : PolynomialMinors := by
  intro a J D lam s ha hd hl hs
  refine ⟨fun I => ?_,fun Y => ⟨normal_clear ha hd lam s Y,response_clear ha hd hl s Y,
    determinant_eq hl.ne D s Y,determinant_poly ha hd hl hs Y⟩⟩
  rw [← Bridge.ratDet_selection]
  exact determinant_poly ha hd hl hs _

theorem AB_RF (ha : 1 ≤ a) : embed (A a)*embed (E a) + embed (B a)*embed (Q a) = 1 := by
  rw [← map_mul,← map_mul,← map_add,AB_identity ha,map_one]

theorem AB_eval (ha : 1 ≤ a) (x : ℝ) :
    (Q a).eval x * (B a).eval x - (-E a).eval x * (A a).eval x = 1 := by
  have ht := congrArg (eval x) (AB_identity ha)
  rw [eval_add,eval_mul,eval_mul,eval_one] at ht
  rw [eval_neg];linear_combination ht

theorem correction_response (ha : 1 ≤ a) {R : Mat RF 2 3} {c : ℝ}
    (he : embed (A a)*response lam R 0 + embed (B a)*response lam R 1 = scalar c) :
    response lam R 0 = scalar c * embed (E a) + embed (B a)*correctionZ a lam R ∧
    response lam R 1 = scalar c * embed (Q a) - embed (A a)*correctionZ a lam R := by
  rw [← he,correctionZ]
  constructor
  · linear_combination -response lam R 0 * AB_RF ha
  · linear_combination -response lam R 1 * AB_RF ha

theorem correction_eq (a : ℕ) (lam : ℝ) (R : Mat RF 2 3) :
    correctionZ a lam R = embed (Q a)*response lam R 0 + embed (-E a)*response lam R 1 := by
  rw [correctionZ,map_neg,neg_mul,sub_eq_add_neg]

theorem correction_grade (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0)
    {Y : Three a} {c : ℝ}
    (he : ratDet (matrix a D lam s) Y = scalar c) :
    RGrade (2*(J:ℤ)-1) (embed (bothProduct D lam)*correctionZ a lam (rowsOn a D lam s Y)) := by
  rw [determinant_eq hl.ne] at he
  have hg := combined_grade ha hd hl s Y (P := Q a) (Q := -E a) (by rw [Q_degree ha];omega)
    (by rw [natDegree_neg,E_degree ha];omega)
  dsimp only at hg
  rw [← correction_eq] at hg
  obtain ⟨p,_,hp⟩ := hg
  have ht : RGrade (↑(2*J+r a:ℕ)) (embed (B a*p)) := by
    rw [map_mul,hp,mul_left_comm,eq_sub_iff_add_eq'.mpr (correction_response ha he).1.symm,
      mul_sub]
    refine (clears_iff.mp (response_clear ha hd hl s Y 0)).sub ?_
    rw [Nat.cast_add]
    exact RGrade.mul ⟨_,grade_nat.mpr (both_degree D lam).le,rfl⟩
      ((show RGrade (r a) (embed (E a)) from ⟨_,grade_nat.mpr (E_degree ha).le,rfl⟩).scale c)
  refine ⟨p,?_,hp⟩
  by_cases hn : p = 0
  · exact .inl hn
  obtain ⟨q,hq,hh⟩ := RGrade.iff.mp ht
  rw [embed_injective hh,natDegree_mul (B_ne ha) hn,B_degree ha] at hq
  exact .inr (by omega)

end CriticalFeedback.Reflection
