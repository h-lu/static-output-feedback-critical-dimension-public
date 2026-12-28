module

public import Solution.ClearedRows

/-! # Residues of the two responses on the two pole lists -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
variable {a J : ℕ} {D : Nodes J} {lam s : ℝ}

theorem rowValue_cross {x : ℝ} (hx : ∀ i, x ≠ D.z i) (lam s : ℝ) (Y : Three a) :
    let R := rowsOn a D lam s Y
    rowValue (normal R) x = cross (rowValue (R 0) x) (rowValue (R 1) x) := by
  dsimp only
  funext j
  obtain ⟨k,l,h⟩ := cross_component j
  rw [rowValue,normal,h,h]
  exact (((rows_regular hx lam s Y 0 k).mul (rows_regular hx lam s Y 1 l)).sub
    ((rows_regular hx lam s Y 0 l).mul (rows_regular hx lam s Y 1 k))).actual

theorem response_first (hd : Valid a D) (hl : lam < 0) (s : ℝ) (Y : Three a)
    (k : Fin 2) (i : Fin J) :
    let R := rowsOn a D lam s Y
    Res (D.z i) (response lam R k)
      (-s * D.ξ i * dot (rowValue (R k) (lam*D.z i))
        (cross (Lrows a D lam s Y i) (Trows a D lam s Y i)) / D.z i) := by
  dsimp only
  have ht := Res.sum (s := univ) fun j _ => (normal_res hd lam s Y i j).left
    (rows_regular (fun r => ((hd.neg hl i).trans (hd.pos r)).ne) lam s Y k j).stretch_at
  apply Res.div _ (Val.var _) (hd.pos i).ne'
  simp only [dot,rowValue,mul_sum]
  convert ht using 1
  · rfl
  exact sum_congr rfl fun _ _ => by ring

theorem response_second (hd : Valid a D) (hl : lam < 0) (s : ℝ) (Y : Three a)
    (k : Fin 2) (i : Fin J) :
    let R := rowsOn a D lam s Y
    Res (D.z i / lam) (response lam R k)
      (-s * D.ξ i * perp a (D.z i/lam) k *
        dot (rowValue (normal R) (D.z i/lam)) (Lrows a D lam s Y i) / D.z i) := by
  dsimp only
  have hs (j) : Res (D.z i / lam) (stretch lam (rowsOn a D lam s Y k j))
      (-poleCoeff a D lam s Y k j i / lam) := by
    apply Res.stretch_at _ hl.ne
    rw [mul_div_cancel₀ _ hl.ne]
    exact rows_res hd _ _ _ _ _ _
  have hm := Res.sum (s := univ) fun j _ => (hs j).mul
    (normal_val (fun r => ((hd.neg_div hl i).trans (hd.pos r)).ne) lam s Y j)
  convert hm.div (Val.var _) (hd.neg_div hl i).ne using 1
  · rfl
  simp only [dot,poleCoeff,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => by field_simp [hl.ne,(hd.pos i).ne']

theorem weighted_first {F G L T : Fin 3 → ℝ} {A B : ℝ}
    (he : ∀ j, L j = A*F j + B*G j) (c z α β : ℝ) :
    α * (c * dot F (cross L T) / z) + β * (c * dot G (cross L T) / z) =
      (α*B-β*A) * (c * dot (cross F G) T / z) := by
  have hf : dot F (cross L T) = B * dot (cross F G) T := by
    simp [dot_three,cross,he];ring
  have hg : dot G (cross L T) = -A * dot (cross F G) T := by
    simp [dot_three,cross,he];ring
  rw [hf,hg];ring

theorem combined_first (hd : Valid a D) (hl : lam < 0) (hs : (system a D lam s).det ≠ 0)
    (Y : Three a) (i : Fin J) (P Q : RPoly) :
    let R := rowsOn a D lam s Y
    let x := D.z i
    Res x (embed P * response lam R 0 + embed Q * response lam R 1)
      ((P.eval x * (B a).eval x - Q.eval x * (A a).eval x) *
        (-s * D.ξ i * dot (rowValue (normal R) (lam*x)) (Trows a D lam s Y i) / x)) := by
  dsimp only
  have he (j) := rows_nodes hd hl hs Y i j
  simp only [Fin.sum_univ_two,omega,cons_val_zero,cons_val_one] at he
  rw [rowValue_cross (fun j => ((hd.neg hl i).trans (hd.pos j)).ne),
    ← weighted_first (L := Lrows a D lam s Y i)
      (F := rowValue (rowsOn a D lam s Y 0) (lam*D.z i))
      (G := rowValue (rowsOn a D lam s Y 1) (lam*D.z i)) (A := (A a).eval (D.z i))
      (B := (B a).eval (D.z i)) he]
  exact ((response_first hd hl s Y 0 i).left (Val.poly _ P)).add
    ((response_first hd hl s Y 1 i).left (Val.poly _ Q))

theorem combined_second (hd : Valid a D) (hl : lam < 0) (s : ℝ) (Y : Three a)
    (i : Fin J) (P Q : RPoly) :
    let R := rowsOn a D lam s Y
    let x := D.z i/lam
    Res x (embed P * response lam R 0 + embed Q * response lam R 1)
      ((P.eval x * (B a).eval x - Q.eval x * (A a).eval x) *
        (-s * D.ξ i * dot (rowValue (normal R) x) (Lrows a D lam s Y i) / D.z i)) := by
  dsimp only
  convert ((response_second hd hl s Y 0 i).left (Val.poly _ P)).add
    ((response_second hd hl s Y 1 i).left (Val.poly _ Q)) using 1
  simp [perp];ring

end CriticalFeedback.Reflection
