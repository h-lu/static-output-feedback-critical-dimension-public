module

public import Solution.CenterFactor

/-!
# Changing the dilation of every row of one list

At a maximal degree, equality holds in each of the two separate
index bounds, so the new scalar factor is independent of the selection.
-/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {n a b k l d : ℕ} {H : Generators n} {t : Fin n → Option Bool} {M : Form n}

@[expose] def advance (q : ℝ) (t : Fin n → Option Bool) (M : Form n) : Form n :=
  Matrix.of fun i j => if t i = some false then dilHom q (M i j) else M i j

@[expose] def boost (q : ℝ) (t : Fin n → Option Bool) (z : Fin n → ℕ → ℝ)
    (i : Fin n) (j : ℕ) := q^(if t i = some false then j else 0) * z i j

theorem advance_expand (q : ℝ) (t : Fin n → Option Bool) (W : Form n) (D : Fin n → ℕ)
    (z : Fin n → ℕ → ℝ)
    (h : ∀ i j, M i j = ∑ r ∈ range (D i+1), C (z i r) * X^r * C ((W i j).coeff r)) :
    ∀ i j, advance q t M i j = ∑ r ∈ range (D i+1),
      C (boost q t z i r) * X^r * C ((W i j).coeff r) := by
  intro i j
  rw [advance,of_apply,h]
  by_cases ht : t i = some false
  · simp only [ht,ite_true,map_sum,map_mul,map_pow,dilHom_C,dilHom_X,boost,mul_pow]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [boost,ite_eq_right ht,pow_zero,one_mul]

theorem advance_leading (q : ℝ) (hk : #(group t true) = k) (hl : #(group t false) = l)
    (h : ∀ i, tagged a b H (t i) (M i)) (hd : spanGrade a b k l = d) :
    (advance q t M).det.coeff d = q^(l*b-l.choose 2) * M.det.coeff d := by
  choose z hz using fun i => (h i).row
  let W : Form n := Matrix.of fun i => tagRow H (t i) (M i)
  let D := fun i => tagDegree a b (t i)
  rw [rowExpansion M W D z hz,
    rowExpansion (advance q t M) W D (boost q t z) (advance_expand q t W D z hz),
    finsetSum_coeff,finsetSum_coeff,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  by_cases he : (Matrix.of fun i j => (W i j).coeff (u i)).det = 0
  · simp only [he,map_zero,mul_zero,coeff_zero]
  have hb := group_bounds (H := H) (a := a) (b := b) (M := M) hk hl (u := u)
    (fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hu i))) he
  rw [← map_mul,← map_mul,mul_comm (X^_),mul_comm (X^_),coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split
  next e =>
    rw [spanGrade_eq] at hd
    have ht := hb.2.2 (by omega)
    have hpow : (∏ i, boost q t z i (u i)) = q^(l*b-l.choose 2) * ∏ i, z i (u i) := by
      simp only [boost,prod_mul_distrib,prod_pow_eq_pow_sum]
      rw [← show (∑ i ∈ group t false, u i) = l*b-l.choose 2 by omega,group,sum_filter]
    rw [hpow,mul_assoc]
  next => rw [mul_zero]

theorem step_dil (q : ℝ) (G : Vec n) (i : ℕ) : step q (dil q G) i = step q G (i+1) := by
  funext j
  change dilHom (q^i) (dilHom q (G j)) = dilHom (q^(i+1)) (G j)
  rw [dilHom_mul,pow_succ']

@[expose] def nextG (q : ℝ) (H : Generators n) : Generators n := ⟨H.F,dil q H.G⟩

theorem leading_shiftRows (q : ℝ) (hn : n = k+l) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (hd : spanGrade a b k l = d) :
    (shiftRows k q (nextG q H)).det.coeff d = q^(l*b-l.choose 2) * (shiftRows k q H).det.coeff d := by
  subst n
  let t (i : Fin (k+l)) := if i.val < k then some true else some false
  have he : shiftRows k q (nextG q H) = advance q t (shiftRows k q H) := by
    ext i j : 1
    simp only [advance,t,shiftRows,of_apply,nextG]
    split <;> simp [step_dil,dilHom_step]
  rw [he]
  apply advance_leading (a := a) (H := H) (k := k) q _ _ _ hd
  · rw [group,card_filter,Fin.sum_univ_add];simp [t]
  · rw [group,card_filter,Fin.sum_univ_add];simp [t]
  intro i
  simp only [t,shiftRows,of_row]
  split
  · exact indexedRow.step hf q _
  · exact indexedRow.step hg q _

end CriticalFeedback.Dilation
