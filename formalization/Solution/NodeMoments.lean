module

public import Solution.TestDegrees

/-! # Positive node weights and identities for the moving moments -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {w : Fin (ell d) → ℝ} {f g : RPoly}

theorem nodes.negative (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    w i < 0 := ((nodeRule d hd hm).2.2.2.2.2 _ h).1 i |>.1

theorem nodes.p_pos (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    0 < pVal d (w i) := (((nodeRule d hd hm).2.2.2.2.2 _ h).1 i).2.2.1

theorem nodes.weight_pos (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    0 < (weightP d).eval (w i) := (((nodeRule d hd hm).2.2.2.2.2 _ h).1 i).2.2.2.1

theorem nodes.formula (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    (weightP d).eval (w i) * (K d).eval (w i) = κ d * (Q d).eval (w i) :=
  (((nodeRule d hd hm).2.2.2.2.2 _ h).1 i).2.2.2.2.1

@[expose] def nodeWeight (d : Size) (z : ℝ) := 1 / ((derivative (E d)).eval z * (Q d).eval z)

theorem nodes.pos (h : nodes d w) (hd : d.valid) (hm : d.moving) (i : Fin (ell d)) :
    0 < nodeWeight d (w i) := by
  have he := h.deriv hd hm i
  have hq := h.Q_ne hd hm i
  have ht := div_pos (h.p_pos hd hm i) (sq_pos_of_ne_zero hq)
  convert ht using 1
  unfold nodeWeight pVal
  field_simp

theorem moment_add (d : Size) (w : Fin (ell d) → ℝ) (f g : RPoly) :
    momentAt d w (f+g) = momentAt d w f + momentAt d w g := by
  simp only [momentAt,eval_add,add_div,sum_add_distrib]

theorem moment_scale (d : Size) (w : Fin (ell d) → ℝ) (f : RPoly) (a : ℝ) :
    momentAt d w (C a*f) = a * momentAt d w f := nodalMean_scale _ _ _ _ _

theorem nodes.moment_E (h : nodes d w) (p : RPoly) : momentAt d w (E d*p) = 0 := by
  simp [momentAt,h.2]

theorem nodes.moment_Q (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (hf : grade ((ell d:ℤ)-1) f) : momentAt d w (Q d*f) = f.coeff (ell d-1) := by
  apply ((nodeRule d hd hm).2.2.2.2.2 w h).2
  exact grade_nat.mp (hf.mono (by omega))

theorem nodes.moment_Q_zero (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (hf : grade ((ell d:ℤ)-2) f) : momentAt d w (Q d*f) = 0 := by
  rw [h.moment_Q hd hm (hf.mono (by omega))]
  rcases hf with rfl|hf
  · exact coeff_zero _
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem moment_square (d : Size) (w : Fin (ell d) → ℝ) (f g : RPoly) :
    momentAt d w (f^2-X*g^2) =
      ∑ i, nodeWeight d (w i) * ((f.eval (w i))^2-w i*(g.eval (w i))^2) := by
  simp only [momentAt,nodeWeight,eval_sub,eval_pow,eval_mul,eval_X,one_mul,div_eq_mul_inv]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem nodes.square_zero (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (hf : grade ((ell d:ℤ)-1) f) (hg : grade ((ell d:ℤ)-1) g)
    (he : momentAt d w (f^2-X*g^2) = 0) : f = 0 ∧ g = 0 := by
  rw [moment_square] at he
  exact weightedSquare _ _ _ _ _ h.1 (fun i => ⟨h.negative hd hm i,h.pos hd hm i⟩) hf hg he

theorem nodes.no_relation (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (hg : grade ((ell d:ℤ)-1) g) (he : E d*f + X^lam d*Q d*g = 0) : f = 0 ∧ g = 0 := by
  have hz : g = 0 := by
    apply hg.eval_zero h.1
    intro i
    have ht := congrArg (Polynomial.eval (w i)) he
    simp only [eval_add,eval_mul,h.2,zero_mul,zero_add,eval_pow,eval_X,eval_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left
      (mul_ne_zero (pow_ne_zero _ (h.negative hd hm i).ne) (h.Q_ne hd hm i))
  rw [hz,mul_zero,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left (node_degrees hd hm).1.ne_zero,hz⟩

end CriticalFeedback.Dilation.Move
