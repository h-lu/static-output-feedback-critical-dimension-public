module

public import Solution.GraphCost

/-! # Polynomial representatives for every minor of the twisted Hankel block -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation

variable {d : Size} {l : Block} {j : ℕ} {q c : ℝ} {G : Graph}

theorem graph_top (d : Size) (l : Block) (q c : ℝ) (G : Graph) (x : Fin d.N) (y : Fin d.m) :
    graphFrame d l q c G (slot true x) y =
      if y.val < l.i then (if x.val = y.val then 1 else 0)
      else if l.i+l.k ≤ y.val ∧ l.i ≤ x.val ∧ x.val < l.i+l.r then
        sg l.i * anti l.r G.b q c (x.val-l.i) (d.m-1-y.val)
      else 0 := by
  simp only [graphFrame,of_apply,slot_val,ite_true,ite_eq_left x.isLt,sg]

theorem graph_bot (d : Size) (l : Block) (q c : ℝ) (G : Graph) (x : Fin d.N) (y : Fin d.m) :
    graphFrame d l q c G (slot false x) y =
      if l.i ≤ y.val ∧ x.val = y.val-l.i then 1 else 0 := by
  simp [graphFrame,slot_val]

theorem graph_pivot (d : Size) (l : Block) (q c : ℝ) (G : Graph) (x y : Fin d.m) :
    graphFrame d l q c G (prefixIndex d.room l.i x) y = (1 : Mat RF d.m d.m) x y := by
  rw [← slot_prefix d l,Matrix.one_apply]
  by_cases hx : x.val < l.i
  · rw [show initial l.i x = true by simp [initial,hx],graph_top]
    simp only [prefixOrder,ite_eq_left hx]
    split_ifs <;> first | rfl | omega
  rw [show initial l.i x = false from decide_eq_false hx,graph_bot]
  have he : (prefixOrder d l x).val = x.val-l.i := ite_eq_right hx
  rw [he]
  split_ifs <;> first | rfl | omega

theorem graph_submatrix (hl : l.ok d) (I : Fin j → Fin l.r) {J : Fin j → Fin l.r}
    (hj : StrictMono J) :
    ((graphFrame d l q c G).submatrix (minorIndex hl I J) id).submatrix
      (replaced hl J) (replaced hl J) =
      sg l.i • (hankel l.r G.b q c).submatrix I J := by
  apply Matrix.ext
  intro s t
  have he := replaced_inj hl hj
  have hm := hl.bounds
  have hs : (replaced hl J t).val = d.m-1-(J t).val := rfl
  have hb : l.i+l.k ≤ (replaced hl J t).val := by unfold Block.ok at hl;omega
  simp only [submatrix_apply,id_eq,minorIndex,minorList,minorOrder,he.extend_apply,
    graph_top,Matrix.smul_apply,smul_eq_mul,hankel,of_apply]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),
    show d.m-1-(replaced hl J t).val = (J t).val by omega,Nat.add_sub_cancel_left]

theorem graph_minor (hl : l.ok d) (I : Fin j → Fin l.r) {J : Fin j → Fin l.r}
    (hj : StrictMono J) :
    ((graphFrame d l q c G).submatrix (minorIndex hl I J) id).det =
      sg l.i ^ j * ((hankel l.r G.b q c).submatrix I J).det := by
  rw [det_changed _ (replaced_inj hl hj),graph_submatrix hl I hj,Matrix.det_smul,Fintype.card_fin]
  intro x hx y
  rw [submatrix_apply,minorIndex,minorList,minorOrder,
    Function.extend_apply' _ _ _ hx,Function.extend_apply' _ _ _ hx,slot_prefix]
  exact graph_pivot d l q c G x y

theorem graph_grade {e : ℕ → ℝ} {H : ℕ → Generators d.m}
    {ω : Blade (d.N+d.N) d.m} (hd : d.valid) (hl : l.ok d)
    (hh : ∀ n, paired d.D d.dG (H n)) (hw : stackLimit d q c e H ω)
    (hy : represents ω G.w (graphFrame d l q c G)) :
    minorGrade d l q c G := by
  intro j I J _ hj
  refine ⟨C (sign l.i ^ j) * ω (minorIndex hl I J),(minor_grade hd hl hh hw I hj).scale _,?_⟩
  rw [map_mul,embed_C,map_pow,hy _,graph_minor hl I hj]
  change sg l.i ^ j * (_ * (sg l.i ^ j * _)) = _
  rw [mul_left_comm,← mul_assoc (sg l.i ^ j) (sg l.i ^ j),← mul_pow,sg_sq,one_pow,one_mul]

end CriticalFeedback.Dilation
