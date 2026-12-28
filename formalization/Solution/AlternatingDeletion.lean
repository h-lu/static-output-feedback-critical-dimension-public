module

public import Solution.ShiftedCovector

/-! # Alternating dependence with exactly three surviving terms -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {x : Sample s}

theorem sumThree {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → RPoly)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ t, t ≠ i → t ≠ j → t ≠ k → f t = 0) :
    ∑ u, f u = f i + (f j + f k) := by
  rw [← Finset.sum_subset (subset_univ ({i,j,k} : Finset ι)) (fun u _ hu => by
    simp only [mem_insert,mem_singleton,not_or] at hu;exact h u hu.1 hu.2.1 hu.2.2)]
  simp [hij,hik,hjk]

theorem sampleAt.dependence (hx : sampleAt s q x) (hs : s.valid) (Y Z : Vec s.n) :
    let U := covector s q x
    (baseMat s.f s.g 1 q x.rows Y).det * applyV U Z =
      -(C (sign s.g) * (delMat (s.f-1) s.g q x.rows Y Z).det) * (C x.α * X^s.f * x.J) +
        (-(delMat s.f (s.g-1) q x.rows Y Z).det * (C x.β * X^s.g * x.W) +
          (baseMat s.f s.g 1 q x.rows Z).det * applyV U Y) := by
  have hf := hs.1
  have hg := hs.2.1
  have hn : s.n = s.f+s.g+1 := rfl
  let i : Fin s.n := ⟨s.f-1,by omega⟩
  let j : Fin s.n := ⟨s.f+s.g-1,by omega⟩
  let k : Fin s.n := ⟨s.f+s.g,by omega⟩
  have hi : i.val = s.f-1 := rfl
  have hj : j.val = s.f+s.g-1 := rfl
  have hk : k.val = s.f+s.g := rfl
  dsimp only
  rw [alternating_dependence,sumThree _ i j k (by omega) (by omega) (by omega)]
  · rw [del_F_update hn hf _ _ _ _ i hi,del_G_update hn hg _ _ _ _ j hj,
      base_update _ _ hn k hk,baseMat_F Y i (by omega),baseMat_G Y j (by omega) (by omega),
      baseMat_last _ k hk,show i.val+1 = s.f by omega,show j.val-s.f+1 = s.g by omega,
      hx.J,hx.W]
  · intro r hr hr' hr''
    rcases lt_or_ge r.val s.f with h|h
    · rw [baseMat_F _ r h,hx.F _ (by omega),mul_zero]
    · rw [baseMat_G _ r h (by omega),hx.G _ (by omega),mul_zero]

theorem sampleAt.wedge_raw (hx : sampleAt s q x) (hs : s.valid) (i j : Fin s.n) :
    let U := covector s q x
    C (q^s.pow) * X^s.pow * wedge U (dil q U) i j =
      C x.σ * (C (sign s.g) * (delMat (s.f-1) s.g q x.rows (unitV i) (unitV j)).det *
        (C x.α * X^s.f * x.J) +
        (delMat s.f (s.g-1) q x.rows (unitV i) (unitV j)).det *
          (C x.β * X^s.g * x.W)) := by
  have he := hx.dependence hs (unitV i) (unitV j)
  dsimp only at he ⊢
  rw [applyV_unitV,applyV_unitV] at he
  have hi := hx.shift (unitV i)
  have hj := hx.shift (unitV j)
  rw [applyV_unitV] at hi hj
  rw [wedge,of_apply,mul_sub,mul_left_comm _ (covector s q x i),mul_left_comm _ (covector s q x j),
    hi,hj]
  linear_combination -C x.σ * he

theorem Lists.valid.MJ (hs : s.valid) :
    MJ s q x = delForm (s.f-1) s.g q x.rows (sign s.g*x.σ*x.α / q^s.pow) := by
  have := hs.powF
  unfold Dilation.MJ delForm
  rw [show ν (s.f-1) s.g = s.pow+1-s.f by omega]

theorem Lists.valid.MW (hs : s.valid) :
    MW s q x = delForm s.f (s.g-1) q x.rows (x.σ*x.β / q^s.pow) := by
  have := hs.powG
  unfold Dilation.MW delForm
  rw [show ν s.f (s.g-1) = s.pow+1-s.g by omega]

end CriticalFeedback.Dilation
