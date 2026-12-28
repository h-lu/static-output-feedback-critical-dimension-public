module

public import Solution.RatioInterpolation

/-! # The determinant with the second list missing its zeroth shift -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {n k l a K r : ℕ} {H : Generators n} {q : ℝ}

theorem last_move (hn : n = k+l+1) (q : ℝ) (H : Generators n) :
    (baseMat k l 0 q (nextG q H) H.G).det =
      C (sign l) * (shiftRows k q H).det := by
  let i : Fin n := ⟨k,by omega⟩
  let j : Fin n := ⟨k+l,by omega⟩
  have hi : i.val = k := rfl
  have hj : j.val = k+l := rfl
  apply det_move_rev _ _ i j _ (by omega)
  · rw [baseMat_last _ _ hj]
    simp [shiftRows,of_row,hi,step_zero]
  intro x y h
  funext u
  simp only [shiftRows,baseMat,of_apply,nextG,step_dil,Nat.add_zero]
  split_ifs <;> first | omega | congr 1
  all_goals omega

theorem repeat_last (hn : n = k+l+1) (q : ℝ) (H : Generators n) {i : ℕ} (hi : i < l) :
    (baseMat k l 0 q (nextG q H) (dil (q^(i+1)) H.G)).det = 0 := by
  let x : Fin n := ⟨k+i,by omega⟩
  let y : Fin n := ⟨k+l,by omega⟩
  have hx : x.val = k+i := rfl
  have hy : y.val = k+l := rfl
  apply Matrix.det_zero_of_row_eq (show x ≠ y by omega)
  rw [baseMat_last _ _ hy,baseMat_G _ _ (by omega) (by omega),hx,Nat.add_sub_cancel_left,
    Nat.add_zero,nextG,step_dil]
  rfl

theorem zero_low_row (hn : n = k+l+1) (hf : gradeV a H.F) (hg : gradeV K H.G)
    (hr : spanGrade a K k (l+1) = r) {j : ℕ} (hj : j < K-l) :
    (baseMat k l 0 q (nextG q H) (coeffRow H.G j)).det.coeff r = 0 := by
  have ht : gradeV K (nextG q H).G := fun i => (hg i).dilHom _
  have hh : grade (spanGrade a K k l)
      (baseMat k l 0 q (nextG q H) (constV (vCoeff H.G j))).det :=
    (base_bounds hn q 0 (H := nextG q H) hf ht
      (Y := constV (vCoeff H.G j)) (p := none) (grade_constV _)).2
  rw [spanGrade_right] at hr
  rw [coeffRow,base_scale hn]
  rcases hh.shift j with h|h
  · rw [h,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem last_interpolation (hn : n = k+l+1) (hq : validQ q)
    (hf : gradeV a H.F) (hg : gradeV K H.G) (hl : l ≤ K) (hr : spanGrade a K k (l+1) = r) :
    sign l * (shiftRows k q H).det.coeff r =
      (baseMat k l 0 q (nextG q H) (coeffRow H.G K)).det.coeff r *
        ∏ i ∈ range l, (1-q^(i+1)) := by
  let c := fun j => (baseMat k l 0 q (nextG q H) (coeffRow H.G j)).det.coeff r
  have hz (i : ℕ) (hi : i < l) : ∑ j ∈ range (K+1), (q^(i+1))^j*c j = 0 := by
    unfold c
    rw [← dil_last_coeff hn hg,repeat_last hn _ _ hi,coeff_zero]
  have he := dil_last_coeff (q := q) hn hg 1 r
  rw [show dil 1 H.G = H.G by simpa only [step,pow_zero] using step_zero q H.G,
    last_move hn,coeff_C_mul] at he
  simp only [one_pow,one_mul] at he
  exact he.trans (ratio_eval hq hl c (fun _ hj => zero_low_row hn hf hg hr hj) hz)

theorem factors_split {g : ℕ} (hg : 0 < g) (q : ℝ) :
    (∏ j ∈ range g, (q^g-q^j)) =
      q^(g.choose 2) * ((q^g-1)*∏ j ∈ range (g-1), (q^(j+1)-1)) := by
  calc
    _ = ∏ j ∈ range g, q^j*(q^(g-1-j+1)-1) := by
      refine prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [mul_sub,← pow_add,show j+(g-1-j+1)=g by omega,mul_one]
    _ = _ := by
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_range_id,← Nat.choose_two_right,
        prod_range_reflect (fun j => q^(j+1)-1)]
      congr 1
      have he := prod_range_succ (fun j => q^(j+1)-1) (g-1)
      rw [Nat.sub_add_cancel hg,mul_comm] at he
      exact he

theorem factors_cancel (hq : validQ q) (l : ℕ) :
    ∏ j ∈ range l, (q^(j+1)-1) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
  sub_ne_zero.mpr fun h => Nat.succ_ne_zero i (hq.powers (h.trans (pow_zero q).symm))

end CriticalFeedback.Dilation
