module

public import Solution.AlternatingDeletion

/-! # The two normalized minors of a shifted prefix -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {x : Sample s}

theorem Lists.valid.nF (hs : s.valid) : s.n = s.f-1+s.g+2 := by
  have := hs.1
  unfold Lists.n
  omega

theorem Lists.valid.nG (hs : s.valid) : s.n = s.f+(s.g-1)+2 := by
  have := hs.2.1
  unfold Lists.n
  omega

theorem validQ.ne (hq : validQ q) : q ≠ 0 := hq.1.ne

theorem shifted_power {k l p : ℕ} {Q a : ℝ} {A B : RPoly}
    (h : k+l = p+1) (hQ : Q ≠ 0) (he : X^k * A = C (a/Q)*B) (J : RPoly) :
    C Q * X^p * (X * (J*A)) = C a * X^l * J * B := by
  calc
    _ = (C Q * X^l * J) * (X^k * A) := by
      rw [mul_assoc,← mul_assoc (X^p),← pow_succ,← h,pow_add]
      ring
    _ = _ := by
      rw [he,show C a = C Q * C (a/Q) by rw [← map_mul,mul_div_cancel₀ _ hQ]]
      ring

theorem sampleAt.wedge_eq (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q)
    (i j : Fin s.n) :
    let U := covector s q x
    wedge U (dil q U) i j = X * (x.J * MJ s q x i j + x.W * MW s q x i j) := by
  dsimp only
  have hQ := pow_ne_zero s.pow hq.ne
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hQ) (pow_ne_zero s.pow X_ne_zero))
  rw [hx.wedge_raw hs,mul_add X,mul_add (C (q^s.pow) * X^s.pow),hs.MJ,hs.MW,
    shifted_power hs.powF hQ (delForm.clear hs.nF hx.1.1 hx.1.2.1 i j),
    shifted_power hs.powG hQ (delForm.clear hs.nG hx.1.1 hx.1.2.1 i j)]
  simp only [map_mul]
  ring

theorem sampleAt.divided (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q) :
    divided q (covector s q x) = scaleM x.J (MJ s q x) + scaleM x.W (MW s q x) := by
  ext i j : 1
  rw [Dilation.divided,map_apply,hx.wedge_eq hs hq,mul_divByMonic_cancel_left _ monic_X]
  rfl

theorem deletionIdentity : DeletionIdentity := by
  intro s q x hs hq hx
  dsimp only
  refine ⟨hx.divided hs hq,?_⟩
  rw [hs.MJ,hs.MW,← hs.j₀.1,← hs.w₀.1]
  have hf := hx.1.1
  have hg := hx.1.2.1
  exact ⟨delForm.wedgeZero hs.nF hf hg (fun r h h' => hx.shiftF r h (by omega)) hx.shiftG,
    delForm.wedgeZero hs.nG hf hg hx.shiftF (fun r h h' => hx.shiftG r h (by omega)),
    delForm.gradeM hs.nF hf hg,delForm.gradeM hs.nG hf hg,
    fun i h h' => delForm.F hs.nF hf hg i h (by omega),delForm.G hs.nF hf hg,
    delForm.F hs.nG hf hg,fun i h h' => delForm.G hs.nG hf hg i h (by omega)⟩

end CriticalFeedback.Dilation
