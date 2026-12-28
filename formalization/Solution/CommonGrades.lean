module

public import Solution.RowEvaluation

/-! # The common covector and its two adjacent determinants -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {x : Sample s} {H : Generators s.n}

theorem common_bounds (Y : Vec s.n)
    (hf : gradeV s.dF H.F) (hg : gradeV s.dG H.G) (hy : gradeV 0 Y) :
    X^s.pow ∣ common s q H Y ∧ grade (spanGrade s.dF s.dG s.f s.g) (common s q H Y) :=
  base_bounds (k := s.f) (l := s.g) (p := none) rfl q 0 hf hg (Y := Y) hy

theorem common_apply (hf : gradeV s.dF x.rows.F) (hg : gradeV s.dG x.rows.G)
    (Y : Vec s.n) :
    X^s.pow * applyV (covector s q x) Y = C x.σ * common s q x.rows Y := by
  rw [show common s q x.rows Y = ∑ j, common s q x.rows (unitV j) * Y j from
    base_expansion (k := s.f) (l := s.g) (o := 0) (q := q) (H := x.rows) Y rfl]
  rw [applyV,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [covector,← mul_assoc,mul_left_comm,
    Xpow_div (common_bounds (unitV i) hf hg (grade_unitV i)).1,mul_assoc]

theorem sampleAt.apply (hx : sampleAt s q x) (Y : Vec s.n) :
    X^s.pow * applyV (covector s q x) Y = C x.σ * common s q x.rows Y :=
  common_apply hx.1.1 hx.1.2.1 Y

theorem sampleAt.F (hx : sampleAt s q x) (i : ℕ) (hi : i < s.f) :
    applyV (covector s q x) (step q x.rows.F i) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
  rw [hx.apply,mul_zero]
  let r : Fin s.n := ⟨i,by unfold Lists.n;omega⟩
  let t : Fin s.n := ⟨s.f+s.g,by unfold Lists.n;omega⟩
  let Y := step q x.rows.F i
  have he : common s q x.rows Y = 0 := by
    apply Matrix.det_zero_of_row_eq (show r ≠ t by intro h;have := congrArg Fin.val h;dsimp [r,t] at this;omega)
    change baseMat s.f s.g 0 q x.rows Y r = baseMat s.f s.g 0 q x.rows Y t
    rw [baseMat_F _ r hi,baseMat_last _ t rfl]
    rfl
  rw [he,mul_zero]

theorem sampleAt.G (hx : sampleAt s q x) (i : ℕ) (hi : i < s.g) :
    applyV (covector s q x) (step q x.rows.G i) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
  rw [hx.apply,mul_zero]
  let r : Fin s.n := ⟨s.f+i,by unfold Lists.n;omega⟩
  let t : Fin s.n := ⟨s.f+s.g,by unfold Lists.n;omega⟩
  let Y := step q x.rows.G i
  have he : common s q x.rows Y = 0 := by
    apply Matrix.det_zero_of_row_eq (show r ≠ t by intro h;have := congrArg Fin.val h;dsimp [r,t] at this;omega)
    change baseMat s.f s.g 0 q x.rows Y r = baseMat s.f s.g 0 q x.rows Y t
    rw [baseMat_G _ r (by dsimp [r];omega) (by dsimp [r];omega),baseMat_last _ t rfl]
    simp [r,Y]
  rw [he,mul_zero]

theorem sampleAt.Ugrade (hx : sampleAt s q x) (hs : s.valid) :
    gradeV s.h (covector s q x) := by
  intro j
  obtain ⟨hd,h⟩ := common_bounds (q := q) (unitV j) hx.1.1 hx.1.2.1 (grade_unitV j)
  rw [hs.span] at h
  exact ((h.quot hd).mono (by omega : (s.h:ℤ)+s.pow-s.pow ≤ s.h)).scale x.σ

theorem sampleAt.J (hx : sampleAt s q x) :
    applyV (covector s q x) (step q x.rows.F s.f) = C x.α * X^s.f * x.J := hx.2.2.2.2.1

theorem sampleAt.W (hx : sampleAt s q x) :
    applyV (covector s q x) (step q x.rows.G s.g) = C x.β * X^s.g * x.W := hx.2.2.2.2.2

theorem sampleAt.Jgrade (hx : sampleAt s q x) (hs : s.valid) : grade s.jGrade x.J := by
  have h : grade (spanGrade s.dF s.dG (s.f+1) s.g)
      (C x.σ * common s q x.rows (step q x.rows.F s.f)) :=
    (base_bounds (k := s.f) (l := s.g) (p := some true) rfl q 0 hx.1.1 hx.1.2.1
      (Y := step q x.rows.F s.f) (indexedRow.step hx.1.1 q s.f)).2.scale _
  rw [← hx.apply,hx.J,mul_assoc (C x.α),spanGrade_left,hs.span] at h
  exact ((h.strip.unscale hx.2.2.1).strip).mono (by rw [hs.j];omega)

theorem sampleAt.Wgrade (hx : sampleAt s q x) (hs : s.valid) : grade s.wGrade x.W := by
  have h : grade (spanGrade s.dF s.dG s.f (s.g+1))
      (C x.σ * common s q x.rows (step q x.rows.G s.g)) :=
    (base_bounds (k := s.f) (l := s.g) (p := some false) rfl q 0 hx.1.1 hx.1.2.1
      (Y := step q x.rows.G s.g) (indexedRow.step hx.1.2.1 q s.g)).2.scale _
  rw [← hx.apply,hx.W,mul_assoc (C x.β),spanGrade_right,hs.span] at h
  exact ((h.strip.unscale hx.2.2.2.1).strip).mono (by rw [hs.w];omega)

theorem commonGrades : CommonGrades := by
  intro s q x hs _ hx
  exact ⟨hx.apply,hx.F,hx.G,hx.Ugrade hs,hx.Jgrade hs,hx.Wgrade hs⟩

end CriticalFeedback.Dilation
