module

public import Solution.TwoPoleLists
public import Solution.NormalExclusion

/-! # The deformed rows on an arbitrary real matrix of three columns -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
variable {a J : ℕ} {D : Nodes J} {lam s : ℝ} {Y : Three a}

@[expose] def baseRows (a : ℕ) (Y : Three a) : Fin 2 → Row := ![F a Y,G a Y]

@[expose] def Lrows (a : ℕ) (D : Nodes J) (lam s : ℝ) (Y : Three a) := ell a D lam s * Y

@[expose] def Trows (a : ℕ) (D : Nodes J) (lam s : ℝ) (Y : Three a) (i : Fin J) (j : Fin 3) :=
  ∑ k, omega a (D.z i / lam) k * regular a D lam s Y i k j

@[expose] def poleCoeff (a : ℕ) (D : Nodes J) (lam s : ℝ) (Y : Three a)
    (k : Fin 2) (j : Fin 3) (i : Fin J) :=
  s * D.ξ i * perp a (D.z i / lam) k * Lrows a D lam s Y i j

theorem base_apply (Y : Three a) (k : Fin 2) (j : Fin 3) :
    baseRows a Y k j = ∑ l, C (Y l j) * basis a k l := by
  fin_cases k <;> rfl

theorem base_bound (ha : 1 ≤ a) (Y : Three a) (k : Fin 2) :
    rowBound (d a) (baseRows a Y k) := by
  fin_cases k
  · exact F_bound ha Y
  · exact G_bound ha Y

theorem rows_formula (D : Nodes J) (lam s : ℝ) (Y : Three a) (k : Fin 2) (j : Fin 3) :
    rowsOn a D lam s Y k j = embed (baseRows a Y k j) -
      partials D.z (poleCoeff a D lam s Y k j) := by
  rw [rowsOn,Matrix.mul_apply,base_apply,partials]
  simp only [deformed,of_apply,Matrix.map_apply,sub_mul,sum_sub_distrib,sum_mul,
    poleCoeff,Lrows,Matrix.mul_apply,mul_sum,scalar,map_sum,map_mul,sum_div]
  congr 1
  · exact sum_congr rfl fun l _ => by rw [embed_C,mul_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

theorem rows_val {x : ℝ} (hx : ∀ i, x ≠ D.z i) (lam s : ℝ) (Y : Three a)
    (k : Fin 2) (j : Fin 3) :
    Val x (rowsOn a D lam s Y k j)
      ((baseRows a Y k j).eval x - ∑ i, poleCoeff a D lam s Y k j i / (x-D.z i)) := by
  rw [rows_formula]
  exact (Val.poly _ _).sub (partials_val hx _)

theorem val_actual {x y : ℝ} {f : RF} (h : Val x f y) : Val x f (value f x) :=
  h.actual.symm ▸ h

theorem rows_regular {x : ℝ} (hx : ∀ i, x ≠ D.z i) (lam s : ℝ) (Y : Three a)
    (k : Fin 2) (j : Fin 3) :
    Val x (rowsOn a D lam s Y k j) (value (rowsOn a D lam s Y k j) x) :=
  val_actual (rows_val hx _ _ _ _ _)

theorem rows_res (hd : Valid a D) (lam s : ℝ) (Y : Three a)
    (k : Fin 2) (j : Fin 3) (i : Fin J) :
    Res (D.z i) (rowsOn a D lam s Y k j) (-poleCoeff a D lam s Y k j i) := by
  rw [rows_formula,← zero_sub]
  exact (Res.of_val (Val.poly _ _)).sub (partials_res hd.2.1 _ _)

theorem rows_regular_part (hd : Valid a D) (lam s : ℝ) (Y : Three a)
    (k : Fin 2) (j : Fin 3) (i : Fin J) :
    Val (D.z i) (rowsOn a D lam s Y k j + scalar (poleCoeff a D lam s Y k j i) /
      (tRF - scalar (D.z i))) (regular a D lam s Y i k j) := by
  rw [rows_formula,partials,← add_sum_erase _ _ (mem_univ i),add_comm (scalar _ / _),
    ← sub_sub,sub_add_cancel]
  exact (Val.poly _ _).sub (Val.sum fun l hl =>
    Val.simple _ (hd.2.1.ne (mem_erase.mp hl).1.symm))

theorem rows_nodes (hd : Valid a D) (hl : lam < 0) (hs : (system a D lam s).det ≠ 0)
    (Y : Three a) (i : Fin J) (j : Fin 3) :
    Lrows a D lam s Y i j = ∑ k, omega a (D.z i) k *
      value (rowsOn a D lam s Y k j) (lam*D.z i) := by
  have he (k : Fin 2) : value (rowsOn a D lam s Y k j) (lam*D.z i) =
      ∑ l, value (deformed a D lam s k l) (lam*D.z i) * Y l j := by
    rw [rowsOn,Matrix.mul_apply]
    exact (Val.sum fun l _ => (val_actual
      (perturb_values hd hl s (ell a D lam s) i k l)).mul (Val.real _ _)).actual
  simp only [he,Lrows,Matrix.mul_apply,← nodes_ell hd hl hs,atNodes,of_apply,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

theorem matrix_third (hl : lam ≠ 0) (D : Nodes J) (s : ℝ) (Y : Three a) (j : Fin 3) :
    (matrix a D lam s * Y.map scalar) 2 j =
      (embed (A a) * stretch lam (rowsOn a D lam s Y 0 j) +
       embed (B a) * stretch lam (rowsOn a D lam s Y 1 j)) / tRF := by
  simp only [matrix,Matrix.mul_apply,of_apply,cons_val_two,rowsOn,stretch_eq hl,
    Matrix.map_apply,map_sum,map_mul,stretch_scalar,mul_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun l _ => by
    simp [vecHead,vecTail]
    ring

theorem determinant_eq (hl : lam ≠ 0) (D : Nodes J) (s : ℝ) (Y : Three a) :
    ratDet (matrix a D lam s) Y =
      embed (A a) * response lam (rowsOn a D lam s Y) 0 +
      embed (B a) * response lam (rowsOn a D lam s Y) 1 := by
  let R := rowsOn a D lam s Y
  let b := fun j => (embed (A a)*stretch lam (R 0 j)+embed (B a)*stretch lam (R 1 j))/tRF
  have he : matrix a D lam s * Y.map scalar = Matrix.of ![R 0,R 1,b] := by
    ext i j : 1
    fin_cases i
    · rfl
    · rfl
    exact matrix_third hl D s Y j
  change (matrix a D lam s * Y.map scalar).det = _
  rw [he,← dot_cross_matrix,dot_cross,dot_symm]
  simp only [response,normal,dot,Function.comp_apply,sum_div,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold b R;ring

end CriticalFeedback.Reflection
