module

public import Solution.BoundaryBound

/-! # Interpolation in a fixed grade at the moving-case nodes -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {m : ℕ} {p : RPoly}

theorem grade.drop (h : grade m p) (hc : p.coeff m = 0) : grade ((m:ℤ)-1) p := by
  by_cases hp : p = 0
  · exact .inl hp
  have hn : p.natDegree ≠ m := fun he => leadingCoeff_ne_zero.mpr hp
    (by rw [← coeff_natDegree,he,hc])
  have hl := grade_nat.mp h
  exact .inr (by omega)

theorem grade.coeff_zero {a : ℤ} (h : grade a p) (hc : a < m) : p.coeff m = 0 := by
  rcases h with rfl|h
  · exact coeff_zero _
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem grade.interpolate {w : Fin m → ℝ} (h : grade ((m:ℤ)-1) p) (hw : Function.Injective w) :
    p = Lagrange.interpolate univ w fun i => p.eval (w i) := by
  apply Lagrange.eq_interpolate hw.injOn
  rw [card_univ,Fintype.card_fin]
  rcases h with rfl|h
  · simp
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show p.natDegree < m by omega))

theorem interpolate_limit {w : Fin m → ℝ} {f : ℕ → RPoly} {a : Fin m → ℝ}
    (hw : Function.Injective w) (h : ∀ i, grade ((m:ℤ)-1) (f i))
    (ht : ∀ j, Tendsto (fun i => (f i).eval (w j)) atTop (𝓝 (a j))) :
    PolyLimit m f (Lagrange.interpolate univ w a) := by
  refine CoeffTendsto.in_grade ?_ (Eventually.of_forall fun i => grade_nat.mp ((h i).mono (by omega)))
  rw [show f = fun i => Lagrange.interpolate univ w (fun j => (f i).eval (w j)) from
    funext fun i => (h i).interpolate hw]
  simp only [Lagrange.interpolate_apply]
  exact CoeffTendsto.sum (fun i _ => (CoeffTendsto.const _ _).C_mul (ht i))

theorem interpolate_form {n : ℕ} {w : Fin m → ℝ} {M : ℕ → Form n} {a : Fin n → Fin n → Fin m → ℝ}
    (hw : Function.Injective w) (h : ∀ i, gradeM ((m:ℤ)-1) (M i))
    (ht : ∀ j k r, Tendsto (fun i => (M i j k).eval (w r)) atTop (𝓝 (a j k r))) :
    ∃ A, mlim m M A :=
  ⟨Matrix.of fun j k => Lagrange.interpolate univ w (a j k),
    fun j k => interpolate_limit hw (fun i => h i j k) (ht j k)⟩

theorem interpolate_vec {n : ℕ} {w : Fin m → ℝ} {Y : ℕ → Vec n} {a : Fin n → Fin m → ℝ}
    (hw : Function.Injective w) (h : ∀ i, gradeV ((m:ℤ)-1) (Y i))
    (ht : ∀ j r, Tendsto (fun i => (Y i j).eval (w r)) atTop (𝓝 (a j r))) :
    ∃ A, vlim m Y A :=
  ⟨fun j => Lagrange.interpolate univ w (a j),fun j => interpolate_limit hw
    (fun i => h i j) (ht j)⟩

namespace Move
variable {d : Size} {w : Fin (ell d) → ℝ} {t : ℝ}

theorem nodes.partial (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (ht : ∀ i, t ≠ w i) (hp : grade ((ell d:ℤ)-1) p) :
    p.eval t = (E d).eval t * ∑ i, residue d p (w i) / (t-w i) := by
  obtain ⟨he,hl,_⟩ := node_degrees hd hm
  calc
    _ = (Lagrange.interpolate univ w (fun i => p.eval (w i))).eval t :=
      congrArg (Polynomial.eval t) (hp.interpolate h.1)
    _ = _ := by
      rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => ht i),← nodal_eq he hl h.1 h.2]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [residue,nodal_deriv he hl h.1 h.2]
      simp [Lagrange.nodalWeight,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem nodes.E_off (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (ht : ∀ i, t ≠ w i) : (E d).eval t ≠ 0 := by
  rw [nodal_eq (node_degrees hd hm).1 (node_degrees hd hm).2.1 h.1 h.2]
  simp only [Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i)

end Move
end CriticalFeedback.Dilation

