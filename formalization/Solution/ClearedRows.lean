module

public import Solution.NormalResidues

/-! # Bounded numerators of the rows, the normal and the two responses -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (grade gradeV grade_nat gradeV_nat RGrade scaleV applyV
  dilHom coeff_dilHom applyV_scaleV applyV_sub)
variable {a J : ℕ} {D : Nodes J} {lam s : ℝ}

theorem clears_iff {b : RPoly} {r : ℕ} {f : RF} : clears b r f ↔ RGrade r (embed b * f) := by
  rw [RGrade.iff,clears]
  exact exists_congr fun p => ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩

theorem rows_clear (ha : 1 ≤ a) (D : Nodes J) (lam s : ℝ) (Y : Three a) (k : Fin 2)
    (j : Fin 3) : clears (nodeProduct D) (J+d a) (rowsOn a D lam s Y k j) := by
  rw [clears_iff,rows_formula,mul_sub,Nat.cast_add]
  refine RGrade.sub ((factors_grade D.z).mul ?_) ((partials_grade _ _).mono (by omega))
  exact ⟨_,grade_nat.mpr (base_bound ha Y k j),rfl⟩

theorem normal_clear (ha : 1 ≤ a) (hd : Valid a D) (lam s : ℝ) (Y : Three a) (j : Fin 3) :
    clears (nodeProduct D) (J+2*d a) (normal (rowsOn a D lam s Y) j) := by
  let R := rowsOn a D lam s Y
  let b := embed (nodeProduct D)
  have he (k l) : RGrade (↑(J+d a:ℕ)) (b*R k l) := clears_iff.mp (rows_clear ha D lam s Y k l)
  have ht : RGrade (↑(J+d a:ℕ)+↑(J+d a:ℕ)) (b*(b*normal R j)) := by
    obtain ⟨k,l,h⟩ := cross_component j
    rw [normal,h,show b*(b*(R 0 k*R 1 l-R 0 l*R 1 k)) =
        (b*R 0 k)*(b*R 1 l)-(b*R 0 l)*(b*R 1 k) by ring]
    exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
  have hr (i) : Res (D.z i) (b*normal R j) 0 := by
    have hh := (normal_res hd lam s Y i j).left (Val.poly (D.z i) (factors D.z))
    rw [factors_eval,zero_mul] at hh
    exact hh
  rw [clears_iff]
  exact (remove_factors hd.2.1 ht hr).mono (by omega)

theorem extracted_row {n : ℕ} {B : RPoly} {F : RRow} (hf : ∀ j, clears B n (F j)) :
    ∃ P : Row, rowBound n P ∧ ∀ j, embed (P j) = embed B * F j := by
  choose P he hp using hf
  exact ⟨P,hp,fun j => (he j).symm⟩

theorem quot_bound {b c : ℕ} {U P : Row} (hu : rowBound b U) (hp : rowBound c P)
    (he : dot U P = 0) (lam : ℝ) :
    ∃ H : RPoly, X*H = dot U (moveRow lam P) ∧ grade ((b:ℤ)+c-2) H := by
  let V := moveRow lam P - scaleV (C (lam^c)) P
  have hg : gradeV ((c:ℤ)-1) V := by
    intro j
    have ht := grade_nat.mpr (hp j)
    change grade _ (dilHom lam (P j) - C (lam^c) * P j)
    exact ((ht.dilHom lam).sub (ht.scale _)).drop (by
      rw [coeff_sub,coeff_dilHom,coeff_C_mul,sub_self])
  have hr : dot U (moveRow lam P) = applyV U V := by
    change applyV U P = 0 at he
    rw [show V = _ from rfl,applyV_sub,applyV_scaleV,he,mul_zero,sub_zero]
    rfl
  have hd : X ∣ dot U (moveRow lam P) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact dot_move_zero he _
  obtain ⟨H,hH⟩ := hd
  have ht := (gradeV_nat.mpr hu).apply hg
  rw [← hr,hH,← pow_one (X : RPoly)] at ht
  exact ⟨H,hH.symm,ht.strip.mono (by omega)⟩

theorem dot_clear {b : RPoly} {U P : Row} {F G : RRow}
    (hu : ∀ j, embed (U j) = embed b * F j) (hp : ∀ j, embed (P j) = embed b * G j)
    (he : dot F G = 0) : dot U P = 0 := by
  apply embed_injective
  rw [map_zero,← mul_zero (embed b * embed b),← he]
  simp only [dot,map_sum,map_mul,hu,hp,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem response_clear (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0) (s : ℝ) (Y : Three a)
    (k : Fin 2) : clears (bothProduct D lam) (2*J+r a)
      (response lam (rowsOn a D lam s Y) k) := by
  let R := rowsOn a D lam s Y
  obtain ⟨P,hp,hP⟩ := extracted_row (F := R k) (rows_clear ha D lam s Y k)
  obtain ⟨U,hu,hU⟩ := extracted_row (F := normal R) (normal_clear ha hd lam s Y)
  obtain ⟨H,hH,hg⟩ := quot_bound hu hp (dot_clear hU hP (normal_perp R k)) lam
  have he (j) : embed (moveRow lam P j) =
      stretch lam (embed (nodeProduct D)) * stretch lam (R k j) := by
    change embed (dilHom lam (P j)) = _
    rw [stretch_eq hl.ne,← stretch_embed hl.ne,hP,map_mul]
  have ht : embed (dot U (moveRow lam P)) = embed (nodeProduct D) *
      stretch lam (embed (nodeProduct D)) * dot (stretch lam ∘ R k) (normal R) := by
    simp only [dot,map_sum,map_mul,he,hU,mul_sum,Function.comp_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hH,map_mul,stretch_eq hl.ne,both_stretch D hl.ne] at ht
  rw [clears_iff]
  apply RGrade.strip (pow_ne_zero J hl.ne)
  refine ⟨H,hg.mono (by unfold r;omega),?_⟩
  change embed H = scalar (lam^J) * (embed (bothProduct D lam) * response lam R k)
  rw [response,← mul_assoc,← mul_div_assoc,eq_div_iff tRF_ne,mul_comm,tRF,stretch_eq hl.ne]
  exact ht

end CriticalFeedback.Reflection
