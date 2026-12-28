module

public import Solution.RationalValues

/-! # The finite linear system for the simple-pole perturbation -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
variable {a J : ℕ} {D : Nodes J} {lam s : ℝ}

theorem Valid.pos (h : Valid a D) (i : Fin J) : 0 < D.z i := (h.2.2 i).1
theorem Valid.neg (h : Valid a D) (hl : lam < 0) (i : Fin J) : lam*D.z i < 0 :=
  mul_neg_of_neg_of_pos hl (h.pos i)
theorem Valid.neg_div (h : Valid a D) (hl : lam < 0) (i : Fin J) : D.z i / lam < 0 :=
  div_neg_of_pos_of_neg (h.pos i) hl

theorem system_zero (a : ℕ) (D : Nodes J) (lam : ℝ) : system a D lam 0 = 1 := by
  ext i j;rw [Matrix.one_apply];simp [system]

theorem det_analytic {M : ℝ → Mat ℝ J J} (h : ∀ i j, AnalyticAt ℝ (fun s => M s i j) 0) :
    AnalyticAt ℝ (fun s => (M s).det) 0 := by
  simp only [det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i)

theorem system_entry (a : ℕ) (D : Nodes J) (lam : ℝ) (i j : Fin J) :
    AnalyticAt ℝ (fun s => system a D lam s i j) 0 := by
  simp only [system,of_apply,div_eq_mul_inv]
  fun_prop

theorem system_near (a : ℕ) (D : Nodes J) (lam : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (system a D lam s).det ≠ 0 :=
  (det_analytic (system_entry a D lam)).continuousAt.tendsto.eventually_ne
    (by rw [system_zero,det_one];exact one_ne_zero)

theorem ell_analytic (a : ℕ) (D : Nodes J) (lam : ℝ) (i : Fin J) (l : Fin (N a)) :
    AnalyticAt ℝ (fun s => ell a D lam s i l) 0 := by
  have hd := (det_analytic (system_entry a D lam)).inv
    (by rw [system_zero,det_one];exact one_ne_zero)
  have had (j : Fin J) : AnalyticAt ℝ (fun s => (system a D lam s).adjugate i j) 0 := by
    simp only [adjugate_apply]
    apply det_analytic
    intro r k
    by_cases h : r = j
    · subst r; simp only [updateRow_self];exact analyticAt_const
    simp only [updateRow_ne h]
    exact system_entry _ _ _ _ _
  simp only [ell,Matrix.mul_apply,Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (hd.mul (had j)).mul analyticAt_const

@[expose] def perturbRows (a : ℕ) (D : Nodes J) (lam s : ℝ) (H : Mat ℝ J (N a)) :
    Mat RF 2 (N a) :=
  Matrix.of fun k l => embed (basis a k l) -
    ∑ i, scalar (s * D.ξ i * perp a (D.z i / lam) k * H i l) /
      (tRF - scalar (D.z i))

@[expose] def atNodes (a : ℕ) (D : Nodes J) (lam : ℝ) (P : Mat RF 2 (N a)) :
    Mat ℝ J (N a) := Matrix.of fun i l =>
  ∑ k, omega a (D.z i) k * value (P k l) (lam * D.z i)

theorem perturb_values (h : Valid a D) (hl : lam < 0) (s : ℝ) (H : Mat ℝ J (N a))
    (i : Fin J) (k : Fin 2) (l : Fin (N a)) :
    Val (lam*D.z i) (perturbRows a D lam s H k l)
      ((basis a k l).eval (lam*D.z i) -
        ∑ j, s*D.ξ j*perp a (D.z j / lam) k * H j l / (lam*D.z i-D.z j)) :=
  (Val.poly _ _).sub (Val.sum fun j _ => Val.simple _ ((h.neg hl i).trans (h.pos j)).ne)

theorem system_formula (h : Valid a D) (hl : lam < 0) (s : ℝ) (H : Mat ℝ J (N a)) :
    atNodes a D lam (perturbRows a D lam s H) = H ↔ system a D lam s * H = rhs a D lam := by
  have ht : atNodes a D lam (perturbRows a D lam s H) =
      rhs a D lam - (system a D lam s * H - H) := by
    ext i l
    simp only [atNodes,of_apply,fun j k r => (perturb_values h hl s H j k r).actual,
      rhs,system,Matrix.sub_apply,Matrix.mul_apply,mul_sub,sum_sub_distrib,add_mul,sum_add_distrib]
    rw [show (∑ j, (if i = j then (1:ℝ) else 0) * H j l) = H i l from by simp,
      add_sub_cancel_left]
    congr 1
    simp only [mul_sum,← div_mul_eq_mul_div,sum_div,sum_mul]
    rw [sum_comm (s := univ (α := Fin 2))]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [ht]
  rw [sub_eq_iff_eq_add,add_comm,sub_add_cancel,eq_comm]

theorem system_sol (hd : (system a D lam s).det ≠ 0) :
    system a D lam s * ell a D lam s = rhs a D lam := by
  rw [ell,← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]

theorem nodes_ell (h : Valid a D) (hl : lam < 0) (hd : (system a D lam s).det ≠ 0) :
    atNodes a D lam (deformed a D lam s) = ell a D lam s :=
  (system_formula h hl s _).mpr (system_sol hd)

theorem nodeSystem : NodeSystem := by
  intro a J D lam _ h hl
  refine ⟨system_zero _ _ _,ell_analytic _ _ _,system_near _ _ _,fun s hd =>
    ⟨system_sol hd,fun P => ?_,fun i l => congrFun (congrFun (nodes_ell h hl hd).symm i) l⟩⟩
  constructor
  · intro hp
    let H := atNodes a D lam P
    have he : P = perturbRows a D lam s H := Matrix.ext hp.2
    have hs := (system_formula h hl s H).mp (by rw [← he])
    have ht : H = ell a D lam s := by
      rw [ell,← hs,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
    rw [he,ht];rfl
  · rintro rfl
    refine ⟨fun i k l => (perturb_values h hl s (ell a D lam s) i k l).regular,?_⟩
    change ∀ k l, deformed a D lam s k l =
      perturbRows a D lam s (atNodes a D lam (deformed a D lam s)) k l
    rw [nodes_ell h hl hd]
    exact fun _ _ => rfl

end CriticalFeedback.Reflection
