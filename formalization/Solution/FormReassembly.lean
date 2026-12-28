module

public import Solution.ScaledForms

/-! # Reassembling the two full matrix limits -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {n k l : ℕ} {q : ℕ → ℝ} {M : ℕ → Form n} {A B : Form n}

@[simp] theorem scaleM_zero (A : Form n) : scaleM 0 A = 0 :=
  Matrix.ext fun _ _ => zero_mul _

@[simp] theorem scaleM_one (A : Form n) : scaleM 1 A = A :=
  Matrix.ext fun _ _ => one_mul _

@[simp] theorem scaleM_zero_form (p : RPoly) : scaleM p (0 : Form n) = 0 :=
  Matrix.ext fun _ _ => mul_zero _

@[simp] theorem sqM_zero : sqM (0 : Form n) = 0 :=
  Matrix.ext fun _ _ => sqSub_zero

@[simp] theorem mpart_zero (π : ℕ) : mpart π (0 : Form n) = 0 := by
  ext i j : 1
  change parity π 0 = 0
  simp [parity]

theorem parts_form (A : Form n) :
    A = sqM (mpart 0 A) + scaleM X (sqM (mpart 1 A)) := Matrix.ext fun i j => parts_eq (A i j)

theorem mlim.regrade (h : mlim l M A) (hg : ∀ i, gradeM k (M i)) : mlim k M A :=
  fun j r => (h j r).coeffs.in_grade (Eventually.of_forall fun i => grade_nat.mp (hg i j r))

theorem mlim.small (h : mlim k (fun i => scaleM (C (δ (q i))⁻¹) (M i)) A)
    (hq : Tendsto q atTop (𝓝 (-1))) (hv : ∀ i, validQ (q i)) : mlim k M 0 := by
  have ht := h.scaled (delta_limit hq)
  rw [map_zero,scaleM_zero] at ht
  apply ht.congr
  intro i
  ext u v : 1
  change C (δ (q i)) * (C (δ (q i))⁻¹ * M i u v) = _
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (hv i).delta,map_one,one_mul]

theorem mlim.reassemble (hl : l = 0 ∨ l = 1)
    (h : mlim k (fun i => mpart l (M i)) A)
    (hs : mlim k (fun i => scaleM (C (δ (q i))⁻¹) (mpart (1-l) (M i))) B)
    (hq : Tendsto q atTop (𝓝 (-1))) (hv : ∀ i, validQ (q i)) (hg : ∀ i, gradeM k (M i)) :
    mlim k M (scaleM (X^l) (sqM A)) := by
  have ht := hs.small hq hv
  rcases hl with rfl|rfl
  · have he := h.square.add (ht.square.mul (Converges.constant X))
    rw [sqM_zero,scaleM_zero_form,add_zero] at he
    rw [pow_zero,scaleM_one]
    exact (he.congr (fun i => (parts_form (M i)).symm)).regrade hg
  have he := ht.square.add (h.square.mul (Converges.constant X))
  rw [sqM_zero,zero_add] at he
  rw [pow_one]
  exact (he.congr (fun i => (parts_form (M i)).symm)).regrade hg

namespace Move
variable {d : Size} {γ : ℝ} {u : Bool}
  {a : ℕ → FirstData (layout d)} {z : SecondData (layout d)}

theorem along.form_limits (h : along d γ u q a z) (hd : d.valid) (hm : d.moving) :
    mlim (layout d).j₀ (fun i => (a i).MJ) (sqM z.J₀) ∧
    mlim (layout d).w₀ (fun i => (a i).MW) (scaleM (X^lam d) (sqM z.W₀)) := by
  obtain ⟨hq,ha,_,hj,hw,hj',hw'⟩ := h
  have hv := fun i => (ha i).valid
  have hJ := mlim.reassemble (.inl rfl) hj hj' hq hv (fun i => (ha i).grades.2.1)
  rw [pow_zero,scaleM_one] at hJ
  exact ⟨hJ,mlim.reassemble (lam_cases hd hm) hw hw' hq hv (fun i => (ha i).grades.2.2)⟩

end Move
end CriticalFeedback.Dilation
