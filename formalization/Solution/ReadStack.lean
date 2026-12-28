module

public import Solution.ExteriorLimit

/-! # The cover response in coordinates and under change of frame -/

public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {q c ε : ℝ}

abbrev StackMat (d : Size) := Mat RF (d.N+d.N) d.m

@[expose] def readAt (d : Size) (Y : StackMat d) (b : Bool) (i : ℕ) (j : Fin d.m) :=
  if h : i < d.N then coverHom (Y (slot b ⟨i,h⟩) j) else 0

@[expose] def readMat (d : Size) (Y : StackMat d) : Mat RF d.m d.m :=
  Matrix.of fun i j =>
    let k := d.m-1-i.val
    readAt d Y true i.val j + algebraMap ℝ RF (sign i.val) *
      (t * readAt d Y false k j + cover * ∑ s ∈ range (i.val/2),
        readAt d Y false (k+2*(s+1)) j)

theorem read_eq (d : Size) (Y : StackMat d) :
    readStack d Y = t^(d.L-d.a) * (readMat d Y).det := by
  unfold readStack readMat
  simp only [subst_cover]
  congr 2
  apply Matrix.ext
  intro i j
  have hm : d.m ≤ d.N := Nat.le_add_right _ _
  have he (n : ℕ) (hn : n < d.N) :
      (if h : d.N+n < d.N+d.N then coverHom (Y ⟨d.N+n,h⟩ j) else 0) =
      readAt d Y false n j := by
    rw [dite_eq_left (by omega),readAt,dite_eq_left hn]
    rfl
  simp only [of_apply,dite_eq_left (show i.val < d.N+d.N by omega),
    he _ (show d.m-1-i.val < d.N by omega),add_assoc d.N]
  rw [show readAt d Y true i.val j = coverHom (Y ⟨i.val,by omega⟩ j) by
    rw [readAt,dite_eq_left (show i.val < d.N by omega)];rfl]
  congr 4
  exact sum_congr rfl fun s hs => he _ (by have := mem_range.mp hs;omega)

theorem read_mapped (d : Size) (H : Generators d.m) :
    readStack d ((fullStack d.N q c ε H).map embed) = response d q c ε H := by
  rw [read_eq,response]
  congr 2
  apply Matrix.ext
  intro i j
  have hm : d.m ≤ d.N := Nat.le_add_right _ _
  have he (b : Bool) (n : ℕ) (hn : n < d.N) :
      readAt d ((fullStack d.N q c ε H).map embed) b n j =
      pull (entry q c ε n (rowAt H b j)) := by
    rw [readAt,dite_eq_left hn,Matrix.map_apply,slot_entry,cover_embed]
    rfl
  simp only [readMat,of_apply,he true _ (show i.val < d.N by omega),
    he false _ (show d.m-1-i.val < d.N by omega)]
  unfold rowValue
  dsimp only
  congr 4
  exact sum_congr rfl fun s hs => he false _ (by have := mem_range.mp hs;omega)

theorem readAt_mul (d : Size) (Y : StackMat d) (D : Mat RF d.m d.m)
    (b : Bool) (i : ℕ) (j : Fin d.m) :
    readAt d (Y * D) b i j = ∑ k, readAt d Y b i k * coverHom (D k j) := by
  by_cases hi : i < d.N
  · simp [readAt,hi,Matrix.mul_apply,map_sum]
  simp [readAt,hi]

theorem readMat_mul (d : Size) (Y : StackMat d) (D : Mat RF d.m d.m) :
    readMat d (Y * D) = readMat d Y * D.map coverHom := by
  apply Matrix.ext
  intro i j
  simp only [readMat,of_apply,readAt_mul,Matrix.mul_apply,Matrix.map_apply]
  rw [sum_comm (s := range _)]
  simp only [add_mul,sum_mul,sum_add_distrib,mul_assoc,mul_add,mul_sum]

theorem read_mul (d : Size) (Y : StackMat d) (D : Mat RF d.m d.m) :
    readStack d (Y * D) = readStack d Y * coverHom D.det := by
  rw [read_eq,read_eq,readMat_mul,Matrix.det_mul,det_map_ring,mul_assoc]

theorem represents.read {w : Blade (d.N+d.N) d.m} {a : RPoly} {Y : StackMat d}
    {r : Fin d.m → Fin (d.N+d.N)} (h : represents w a Y) (hr : w r ≠ 0) :
    coverHom (embed (w r)) * readStack d (inChart w r) = coverHom (embed a) * readStack d Y := by
  rw [h.chart hr,normalizedBasis,read_mul,det_nonsing_inv,Ring.inverse_eq_inv,h r,
    map_mul,map_inv₀,← mul_assoc,mul_right_comm _ _ (readStack d Y),mul_assoc, mul_inv_cancel₀
      ((map_ne_zero_iff _ coverHom.injective).mpr (h.pivot hr)),mul_one]

end CriticalFeedback.Dilation
