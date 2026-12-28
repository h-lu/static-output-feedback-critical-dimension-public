module

public import Solution.RowBands

/-! # Multiplication of a symbol by a shift or one or two differences -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {π l j k n : ℕ} {c a b : ℝ} {p : ℝ → RPoly} {E O : Vec n}

theorem Signal.shift (h : Signal π p l j c) :
    Signal π (fun q => X*p q) l j ((-1)^π*c) := by
  simpa only [zero_add] using (signal_X π).prod h

theorem Signal.delta (h : Signal π p l j c) :
    Signal π (fun q => C (δ q)*p q) (l+1) j c := by
  simpa only [zero_add,one_mul,Nat.add_comm 1 l] using (signal_delta π).prod h

theorem diff_even (j : ℕ) : Signal 0 (fun _ => (X-1)*ψ j) (j+1) (j+1) (1/2) := by
  simpa only [Nat.add_comm 1 j,mul_one] using signal_even.prod (signal_ψ 0 j)

theorem diff_odd (j : ℕ) : Signal 1 (fun _ => (X-1)*ψ j) j j (-2) := by
  simpa only [zero_add,mul_one] using signal_odd.prod (signal_ψ 1 j)

theorem square_even (j : ℕ) : Signal 0 (fun _ => (X-1)^2*ψ j) (j+2) (j+2) ((1/2)^2) := by
  simpa only [one_mul,Nat.add_comm 2 j,mul_one] using (signal_even.pow 2).prod (signal_ψ 0 j)

theorem square_odd (j : ℕ) : Signal 1 (fun _ => (X-1)^2*ψ j) j j 4 := by
  have ht := (signal_odd.pow 2).prod (signal_ψ 1 j)
  norm_num at ht
  exact ht

theorem peak_eq (π j : ℕ) {r c : ℝ} (h : r * 2^j = c) (E : Vec n) :
    peak π j r E = scaleV (C c * X^(2*j+π)) (sqV (deriv E j)) := by rw [peak,h]

theorem peaks_same (j : ℕ) (ha : a * 2^j = c) (hb : b * 2^j = c) (E O : Vec n) :
    peak 0 j a E + peak 1 j b O =
      scaleV (C c*X^(2*j)) (sqV (deriv E j) + scaleV X (sqV (deriv O j))) := by
  rw [peak_eq _ _ ha,peak_eq _ _ hb]
  funext i
  simp only [Pi.add_apply,scaleV,add_zero,pow_succ]
  ring

theorem peaks_opposite (j : ℕ) (ha : a * 2^j = c) (hb : b * 2^j = -c) (E O : Vec n) :
    peak 0 j a E + peak 1 j b O =
      scaleV (C c*X^(2*j)) (sqV (deriv E j) - scaleV X (sqV (deriv O j))) := by
  rw [peak_eq _ _ ha,peak_eq _ _ hb]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,scaleV,map_neg,add_zero,pow_succ]
  ring

theorem peaks_step (j : ℕ) (ha : a * 2^(j+1) = c) (hb : b * 2^j = c) (E O : Vec n) :
    peak 0 (j+1) a E + peak 1 j b O =
      scaleV (C c*X^(2*j+1)) (sqV (deriv O j) + scaleV X (sqV (deriv E (j+1)))) := by
  rw [peak_eq _ _ ha,peak_eq _ _ hb]
  funext i
  simp only [Pi.add_apply,scaleV,add_zero,show 2*(j+1) = 2*j+1+1 by omega,pow_succ]
  ring

theorem peaks_step_opposite (j : ℕ) (ha : a * 2^(j+1) = -c) (hb : b * 2^j = c) (E O : Vec n) :
    peak 0 (j+1) a E + peak 1 j b O =
      scaleV (C c*X^(2*j+1)) (sqV (deriv O j) - scaleV X (sqV (deriv E (j+1)))) := by
  rw [peak_eq _ _ ha,peak_eq _ _ hb]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,scaleV,map_neg,add_zero,
    show 2*(j+1) = 2*j+1+1 by omega,pow_succ]
  ring

end CriticalFeedback.Dilation.Move
