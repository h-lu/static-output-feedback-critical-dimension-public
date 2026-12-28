module

public import Solution.NodalSum

/-! # Limits under parity, differentiation, contraction and exterior evaluation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n a b c : ℕ} {u v : ℕ → Vec n} {U V : Vec n} {M : ℕ → Form n} {A : Form n}

theorem gradeV.part (h : gradeV a U) (π : ℕ) : gradeV (↑(a/2:ℕ)) (Dilation.part π U) := by
  refine gradeV_nat.mpr fun j => ?_
  have := gradeV_nat.mp h j
  simp only [Dilation.part,Function.comp_apply,parity]
  split
  · exact (evenPart_degree _).trans (by omega)
  exact (oddPart_degree _).trans (by omega)

theorem vlim.part (h : vlim a u U) (π : ℕ) :
    vlim (a/2) (fun i => Dilation.part π (u i)) (Dilation.part π U) := by
  intro j
  refine ⟨gradeV_nat.mp (h.grade.part π) j,
    h.eventually.mono (fun _ hi => gradeV_nat.mp (hi.part π) j),?_⟩
  by_cases hp : π = 0
  · simp only [Dilation.part,Function.comp_apply,parity,hp,ite_true];exact (h j).coeffs.even
  simp only [Dilation.part,Function.comp_apply,parity,ite_eq_right hp];exact (h j).coeffs.odd

theorem vlim.deriv (h : vlim a u U) (k : ℕ) :
    vlim a (fun i => Dilation.deriv (u i) k) (Dilation.deriv U k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp_rw [deriv_succ _ k]
    intro j
    refine (CoeffTendsto.in_grade ?_ ((ih j).2.1.mono fun i hi =>
      (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hi)))
    intro k
    change Tendsto (fun i => (derivative _).coeff _) _ (𝓝 ((derivative _).coeff _))
    simp only [coeff_derivative]
    exact ((ih j).coeffs _).mul_const _

theorem vlim.square (h : vlim a u U) :
    vlim (a*2) (fun i => sqV (u i)) (sqV U) := fun j =>
  (h j).coeffs.square.in_grade ((h j).2.1.mono fun i hi => by
    rw [sqSub_degree];exact Nat.mul_le_mul_right _ hi)

theorem mlim.eventually (h : mlim a M A) : ∀ᶠ i in atTop, gradeM a (M i) :=
  eventually_all.mpr fun j => eventually_all.mpr fun k =>
    (h j k).2.1.mono fun _ => grade_nat.mpr

theorem gradeM.insert {t u : ℤ} (h : gradeM t A) (hu : gradeV u U) : gradeV (u+t) (insertV A U) :=
  fun j => grade.sum univ _ fun i _ => (hu i).mul (h i j)

theorem mlim.insert (h : mlim a M A) (hu : vlim b u U) :
    vlim (b+a) (fun i => insertV (M i) (u i)) (insertV A U) := by
  intro j
  apply CoeffTendsto.in_grade
  · exact CoeffTendsto.sum (fun k _ => (hu k).coeffs.mul (h k j).coeffs)
  filter_upwards [h.eventually,hu.eventually] with i hi hj
  rw [← grade_nat,Nat.cast_add]
  exact hi.insert hj j

theorem mlim.test (h : mlim a M A) (hu : vlim b u U) (hv : vlim c v V) :
    PolyLimit (b+a+c) (fun i => Dilation.test (M i) (u i) (v i)) (Dilation.test A U V) :=
  (h.insert hu).apply hv

theorem vlim.divided {q : ℝ} (h : vlim a u U) :
    mlim (2*a) (fun i => Dilation.divided q (u i)) (Dilation.divided q U) := by
  intro j k
  refine CoeffTendsto.in_grade ?_ (h.eventually.mono fun i hi =>
    bracket_grade (q := q) (hi j) (hi k))
  have hg := h.dilate (tendsto_const_nhds (x := q))
  have he := ((h j).coeffs.mul (hg k).coeffs).sub ((h k).coeffs.mul (hg j).coeffs)
  intro r
  simp only [Dilation.divided,map_apply,coeff_div_X]
  exact he _

end CriticalFeedback.Dilation
