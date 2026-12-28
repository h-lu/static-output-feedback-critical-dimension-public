module

public import Solution.TaggedRows

/-! # Matrices for the common and deleted lists -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {n k l a b : ℕ} {H : Generators n} {Y Z : Vec n}

@[expose] def baseMat (k l o : ℕ) (q : ℝ) (H : Generators n) (Y : Vec n) : Form n :=
  Matrix.of fun i j =>
    if i.val < k then step q H.F (i.val+o) j
    else if i.val < k+l then step q H.G (i.val-k+o) j else Y j

@[expose] def delMat (k l : ℕ) (q : ℝ) (H : Generators n) (Y Z : Vec n) : Form n :=
  Matrix.of fun i j =>
    if i.val < k then step q H.F (i.val+1) j
    else if i.val < k+l then step q H.G (i.val-k+1) j
    else if i.val = k+l then Y j else Z j

@[expose] def tags (k l : ℕ) (p : ℕ → Option Bool) (i : Fin n) : Option Bool :=
  if i.val < k then some true else if i.val < k+l then some false else p i.val

theorem tag_count (k l : ℕ) (p : ℕ → Option Bool) (b : Bool) :
    #(group (tags (n := k+l+1) k l p) b) =
      (if b then k else l) + (if p (k+l) = some b then 1 else 0) := by
  rw [group,card_filter,Fin.sum_univ_castSucc,Fin.sum_univ_add]
  have h (i : Fin l) : k+i.val < k+l := by omega
  cases b <;> simp [tags,h]

theorem tag_count₂ (k l : ℕ) (p : ℕ → Option Bool) (b : Bool) :
    #(group (tags (n := k+l+2) k l p) b) =
      (if b then k else l) + (if p (k+l) = some b then 1 else 0)
        + (if p (k+l+1) = some b then 1 else 0) := by
  rw [← tag_count k l p b,group,card_filter,Fin.sum_univ_castSucc]
  rw [group,card_filter]
  congr 1
  simp [tags,show ¬ k+l+1 < k by omega]

theorem grade_unitV (i : Fin n) : gradeV 0 (unitV i) := by
  intro j
  unfold unitV
  split <;> right <;> simp

theorem grade_constV (Y : Fin n → ℝ) : gradeV 0 (constV Y) :=
  fun _ => grade.const _

@[expose] def cap (a b k l : ℕ) : ℤ :=
  (k:ℤ)*a + (l:ℤ)*b - 2*ν k l

@[expose] def spanGrade (a b k l : ℕ) : ℤ := cap a b k l + ν k l

theorem spanGrade_eq (a b k l : ℕ) : spanGrade a b k l = ((k*a+l*b:ℕ):ℤ) - ν k l := by
  unfold spanGrade cap
  push_cast
  ring

theorem of_row (f : Fin n → Vec n) (i : Fin n) : (Matrix.of f) i = f i := rfl

theorem base_bounds (hn : n = k+l+1) (q : ℝ) (o : ℕ)
    (hf : gradeV a H.F) (hg : gradeV b H.G)
    {p : Option Bool} (h : tagged a b H p Y) :
    let u := k + if p = some true then 1 else 0
    let v := l + if p = some false then 1 else 0
    X^(ν u v) ∣ (baseMat k l o q H Y).det ∧
      grade (spanGrade a b u v) (baseMat k l o q H Y).det := by
  subst n
  dsimp only
  rw [spanGrade_eq]
  apply tagged.det (t := tags k l (fun _ => p)) (H := H)
    (tag_count k l (fun _ => p) true) (tag_count k l (fun _ => p) false)
  intro i
  by_cases hi : i.val < k
  · simpa [of_row,tags,hi,tagged,baseMat] using indexedRow.step hf q (i.val+o)
  by_cases hj : i.val < k+l
  · simpa [of_row,tags,hi,hj,tagged,baseMat] using indexedRow.step hg q (i.val-k+o)
  simpa [of_row,tags,hi,hj,baseMat] using h

@[expose] def plusTag (k : ℕ) (p r : Option Bool) (b : Bool) :=
  k + (if p = some b then 1 else 0) + (if r = some b then 1 else 0)

theorem del_bounds (hn : n = k+l+2) (q : ℝ)
    (hf : gradeV a H.F) (hg : gradeV b H.G)
    {p r : Option Bool} (h : tagged a b H p Y) (g : tagged a b H r Z) :
    let u := plusTag k p r true
    let v := plusTag l p r false
    X^(ν u v) ∣ (delMat k l q H Y Z).det ∧
      grade (spanGrade a b u v) (delMat k l q H Y Z).det := by
  subst n
  dsimp only
  rw [spanGrade_eq]
  let t (i : ℕ) := if i = k+l then p else r
  apply tagged.det (t := tags k l t) (H := H)
    (by rw [tag_count₂];simp [t,plusTag]) (by rw [tag_count₂];simp [t,plusTag])
  intro i
  by_cases hi : i.val < k
  · simpa [of_row,tags,hi,tagged,delMat] using indexedRow.step hf q (i.val+1)
  by_cases hj : i.val < k+l
  · simpa [of_row,tags,hi,hj,tagged,delMat] using indexedRow.step hg q (i.val-k+1)
  by_cases he : i.val = k+l
  · simpa [of_row,tags,hi,hj,delMat,t,he] using h
  simpa [of_row,tags,hi,hj,delMat,t,he] using g

end CriticalFeedback.Dilation
