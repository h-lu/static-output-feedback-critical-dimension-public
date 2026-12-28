module

public import Solution.SurvivingScales

/-! # Scaling the generators preserves both normalized deleted forms -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {k l n : ℕ} {q a b c r : ℝ} {H : Generators n} {s : Lists} {x : Sample s}

theorem delMat_scale (hn : n = k+l+2) (H : Generators n) (a b q : ℝ) (Y Z : Vec n) :
    (delMat k l q (scaledRows H a b) Y Z).det = C (a^k*b^l) * (delMat k l q H Y Z).det := by
  let u (i : Fin n) := if i.val < k then a else if i.val < k+l then b else 1
  have he : ∏ i, u i = a^k*b^l := by
    subst n
    rw [Fin.prod_univ_add]
    simp [u,Fin.prod_univ_add,show ¬ k+l+1 < k by omega]
  rw [← he,map_prod,← det_mul_column]
  apply congrArg Matrix.det
  ext i j : 1
  simp only [delMat,of_apply,scaledRows,step_scale,u]
  split_ifs <;> simp [scaleV]

theorem delForm_rescale {D F : ℕ} (hn : n = k+l+2) (hh : paired D F H)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : c*(a^k*b^l) = r) :
    delForm k l q (scaledRows H a b) c = delForm k l q H r := by
  have ht := hh.scale ha hb
  ext i j : 1
  apply mul_left_cancel₀ (pow_ne_zero (ν k l) (X_ne_zero (R := ℝ)))
  rw [delForm.clear hn ht.1 ht.2.1,delForm.clear hn hh.1 hh.2.1,delMat_scale hn,
    ← mul_assoc,← map_mul,he]

theorem sampleAt.rescaledForms (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    MJ s q (Dilation.rescale x a b 1 1) = MJ s q x ∧ MW s q (Dilation.rescale x a b 1 1) = MW s q x := by
  have hq' := hq.ne
  rw [hs.MJ,hs.MJ,hs.MW,hs.MW]
  constructor
  · apply delForm_rescale hs.nF hx.1 ha hb
    simp only [Dilation.rescale,div_one]
    field_simp
    rw [show a^s.f = a^(s.f-1)*a by rw [← pow_succ,Nat.sub_add_cancel hs.1]]
    ring
  apply delForm_rescale hs.nG hx.1 ha hb
  simp only [Dilation.rescale,div_one]
  field_simp
  rw [show b^s.g = b^(s.g-1)*b by rw [← pow_succ,Nat.sub_add_cancel hs.2.1]]
  ring

namespace Move

@[expose] def changeRows (a b : ℝ) (Y : FourRows n) : FourRows n :=
  ⟨scaleV (C a) Y.A,scaleV (C a) Y.B,scaleV (C b) Y.C,scaleV (C b) Y.D⟩

theorem rowTable_scale (s : Lists) (q : ℝ) (x : Sample s) (a b : ℝ) :
    rowTable s q (Dilation.rescale x a b 1 1) = changeRows a b (rowTable s q x) := by
  unfold rowTable changeRows
  dsimp only [Xe,Xo,Ze,Zo,rescale,scaledRows]
  split_ifs <;> simp only [part_scale,scaleV_mul,← map_mul,mul_assoc,mul_comm,mul_left_comm]

end Move
end CriticalFeedback.Dilation
