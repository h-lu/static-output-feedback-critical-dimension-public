module

public import Solution.ParityInput

/-! # Single and double insertion costs for arbitrary derivative order -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
variable {n k l a b m : ℕ} {H : Generators n} {q c : ℝ}

theorem delForm.costs (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G)
    (hm : cap a b k l = m) (p : Bool) :
    costs (delForm k l q H c) m (if p then a else b) (if p then k else l) (rowAt H p) := by
  intro π j z hπ
  let d := if p then a else b
  let t := if p then k else l
  let V := scaleV (C z) (deriv (part π (rowAt H p)) j)
  let r := 2*j+π
  let Y := scaleV (X^r) (sqV V)
  let Z := scaleV (X^(2*(j+1)+π)) (sqV (deriv V 1))
  have hy : tagged a b H (some p) Y := by
    cases p
    · exact indexedRow.deriv hg π j z hπ
    · exact indexedRow.deriv hf π j z hπ
  have hz : tagged a b H (some p) Z := by
    unfold Z V
    rw [deriv_scale,← deriv_succ]
    cases p
    · exact indexedRow.deriv hg π (j+1) z hπ
    · exact indexedRow.deriv hf π (j+1) z hπ
  have h₁ : spanGrade a b (plusTag k (some p) none true) (plusTag l (some p) none false) =
      (m:ℤ) + ν k l + d - t := by
    cases p <;> simp only [d,t,plusTag,Option.some.injEq,reduceCtorEq,ite_false,
      ite_true,Nat.add_zero,Bool.false_eq_true,spanGrade_left,spanGrade_right]
    all_goals rw [spanGrade,hm]
  have h₂ : spanGrade a b (plusTag k (some p) (some p) true)
      (plusTag l (some p) (some p) false) = (m:ℤ) + ν k l + 2*d - (2*(t:ℤ)+1) := by
    cases p <;> simp only [d,t,plusTag,Option.some.injEq,reduceCtorEq,ite_false,
      ite_true,Nat.add_zero,Bool.false_eq_true,spanGrade_left,spanGrade_right]
    all_goals rw [spanGrade,hm];omega
  constructor
  · intro i
    have he := (del_bounds hn q hf hg hy (Z := unitV i) (r := none) (grade_unitV i)).2.scale c
    rw [h₁,← delForm.insert_eq _ hn hf hg] at he
    unfold Y at he
    rw [insert_scale,scaleV] at he
    exact he.strip.strip.mono (by unfold d t r;omega)
  · have he := (del_bounds hn q hf hg hy hz).2.scale c
    rw [h₂,← delForm.test_eq _ _ hn hf hg] at he
    unfold Y Z at he
    exact he.stripTest.mono (by unfold d t r;omega)

theorem insertionCosts : InsertionCosts := by
  intro s q x hs _ hx
  rw [hs.MJ,hs.MW]
  have hf := hx.1.1
  have hg := hx.1.2.1
  exact ⟨delForm.costs hs.nF hf hg hs.j₀.1 true,delForm.costs hs.nF hf hg hs.j₀.1 false,
    delForm.costs hs.nG hf hg hs.w₀.1 true,delForm.costs hs.nG hf hg hs.w₀.1 false⟩

end CriticalFeedback.Dilation
