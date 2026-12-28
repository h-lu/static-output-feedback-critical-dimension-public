module

public import Solution.TailCross

/-! # The two adjacent coefficients of the shifted covector -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {q : ℝ} {x : Sample s} {d : Size}

theorem jBase_pos (hd : d.valid) (hm : d.moving) : 0 < jBase (layout d) := by
  have ha := hd.1
  have hb := hd.2.1
  unfold jBase
  rcases hm with ho|hm|hn
  · rw [layout_O ho];dsimp only [Size.D];omega
  · rw [layout_M hm];dsimp only [Size.D];omega
  rw [layout_N hn];dsimp only [Size.D];omega

theorem below_top {h j : ℕ} {f g : RPoly} (hh : 0 < h) (hj : 0 < j)
    (hf : grade h f) (hg : grade j g) :
    (f*g).coeff (h+j-1) = f.coeff (h-1)*g.coeff j + f.coeff h*g.coeff (j-1) := by
  let T : Finset (ℕ×ℕ) := {(h-1,j),(h,j-1)}
  have hT : T ⊆ antidiagonal (h+j-1) := by
    intro a ha
    simp only [T,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [mem_antidiagonal] <;> dsimp only <;> omega
  rw [coeff_mul,← sum_subset hT]
  · unfold T
    rw [sum_insert (by simp;omega),sum_singleton]
  intro a ha hna
  rw [mem_antidiagonal] at ha
  simp only [T,mem_insert,mem_singleton,Prod.ext_iff] at hna
  rcases show h < a.1 ∨ j < a.2 by omega with hl|hl
  · rw [coeff_eq_zero_of_natDegree_lt ((grade_nat.mp hf).trans_lt hl),zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt ((grade_nat.mp hg).trans_lt hl),mul_zero]

@[expose] def crossTerm (hs : s.valid) (q : ℝ) (x : Sample s) (ω : ℕ) : ℝ :=
  q^(s.h-1+ω) * crossWeight hs q (jBase s-ω) *
    (applyV (covector s q x) (constV (vCoeff x.rows.G (jBase s-ω)))).coeff (s.h-1+ω)

theorem cross_sum (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) (hj : 0 < jBase s) :
    (applyV (dil q (covector s q x)) (crossRow hs q x.rows.G)).coeff (s.h+jBase s-1) =
      crossTerm hs q x 0 + crossTerm hs q x 1 := by
  have hh := hs.h_pos
  simp only [crossTerm,applyV,finsetSum_coeff,mul_sum,← sum_add_distrib,Nat.add_zero,
    Nat.sub_zero,Nat.sub_add_cancel hh]
  apply sum_congr rfl
  intro i _
  change (dilHom q (covector s q x i) * crossRow hs q x.rows.G i).coeff _ = _
  rw [below_top hh hj (((hx.Ugrade hs) i).dilHom q) (cross_grade hs hq hx i),
    cross_coeff,cross_coeff,coeff_dilHom,coeff_dilHom]
  simp only [constV,vCoeff,Function.comp_apply,coeff_mul_C]
  ring

theorem descending_sum {a k : ℕ} (h : k ≤ a) :
    (∑ i ∈ range k, (a-i)) + k.choose 2 = k*a := by
  rw [Nat.choose_two_right,← sum_range_id,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range k, a := sum_congr rfl fun i hi =>
      Nat.sub_add_cancel ((mem_range.mp hi).le.trans h)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem upper_pos (hs : s.valid) : 0 < upperSum s := by
  have hf := hs.1
  have ha := hs.2.2.1
  apply sum_pos'
  · exact fun _ _ => Nat.zero_le _
  exact ⟨0,mem_range.mpr hf,by omega⟩

theorem sum_tails (hs : s.valid) :
    s.h+s.pow = upperSum s + ∑ i, finalIndex s i := by
  have hg := hs.2.1
  have hl := hs.2.2.2
  have he : ∑ i, finalIndex s i = ∑ i ∈ range s.g, (s.dG-i) := by
    rw [← sum_range_reflect (fun i => s.dG-i) s.g]
    unfold finalIndex
    rw [Fin.sum_univ_eq_sum_range (fun i => jBase s+1+i)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold jBase
    omega
  have ha := hs.span
  rw [spanGrade_eq,ν] at ha
  rw [he,upperSum]
  have := descending_sum hl
  have := descending_sum hs.2.2.1
  omega

theorem crossTerm_eq (hs : s.valid) (hq : validQ q) (x : Sample s) (ω : ℕ) :
    crossTerm hs q x ω = sign s.g / q^s.pow * tailTerm s q x ω := by
  have hh := hs.h_pos
  have hu := upper_pos hs
  have he := sum_tails hs
  have hp : q^(s.h-1+ω)*q^s.pow = q^(upperSum s-1+ω)*q^(∑ i, finalIndex s i) := by
    rw [← pow_add,← pow_add];congr 1;omega
  rw [crossTerm,tailTerm,tail_det hs hq,final_det]
  have hv := vander_ne s hq
  have hn := hq.ne
  field_simp
  linear_combination (crossWeight hs q (jBase s-ω) *
      (applyV (covector s q x) (constV (vCoeff x.rows.G (jBase s-ω)))).coeff (s.h-1+ω)) * hp -
      (q^(upperSum s-1+ω)*q^(∑ i, finalIndex s i) * crossWeight hs q (jBase s-ω) *
      (applyV (covector s q x) (constV (vCoeff x.rows.G (jBase s-ω)))).coeff (s.h-1+ω)) * sign_sq s.g

end CriticalFeedback.Dilation.Move

