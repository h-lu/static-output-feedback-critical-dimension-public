module

public import Solution.NodeValueLimits

/-! # Limits of a rescaled normal with an arbitrary limiting residue scale -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (grade_nat gradeV_nat RGrade vlim normV normV_scale)
variable {a J b : ℕ} {D : Nodes J}

theorem scalar_partials (z u : Fin J → ℝ) (c : ℝ) :
    scalar c * partials z u = partials z (fun i => c * u i) := by
  simp only [partials,scalar,map_mul,mul_sum,mul_div_assoc]

theorem scalar_twoLists (D : Nodes J) (lam c : ℝ) (u v : Fin J → ℝ) :
    scalar c * twoLists D lam u v =
      twoLists D lam (fun i => c * u i) (fun i => c * v i) := by
  rw [twoLists,twoLists,mul_add,scalar_partials,scalar_partials]

theorem clears.scalar_mul {p : RPoly} {f : RF} (h : clears p b f) (c : ℝ) :
    clears p b (scalar c*f) := by
  rw [clears_iff,mul_left_comm]
  exact (clears_iff.mp h).scale _

theorem clears.cleared_scale {p : RPoly} {f : RF} (h : clears p b f) (c : ℝ) :
    Reflection.cleared p (scalar c*f) = C c * Reflection.cleared p f := by
  apply cleared_eq
  rw [mul_left_comm,h.cleared.1,map_mul,scalar_eq]

theorem val_scalar (x c : ℝ) (f : RF) (h : Val x f (value f x)) :
    value (scalar c*f) x = c * value f x := ((Val.real x c).mul h).actual

namespace BadSequence
variable {x : BadSequence a J} {t : ℕ → ℝ} {U : RRow} {ρ : ℝ} {e : Leading}

structure Scaled (x : BadSequence a J) (t : ℕ → ℝ) (ρ : ℝ) (U : RRow) : Prop where
  ratio : Tendsto (fun i => t i * x.s i) atTop (𝓝 ρ)
  H : ∀ j, RFConverges (nodeProduct x.D) (J+2*d a) (fun i => scalar (t i) * x.H i j) (U j)

namespace Scaled
variable (h : Scaled x t ρ U)
include h

theorem Hfrac (j : Fin 3) : FracLim atTop (fun i => scalar (t i)*x.H i j) (U j) :=
  (h.H j).frac

theorem values {v : ℝ} (hv : ∀ r, v ≠ x.D.z r) (j : Fin 3) :
    Tendsto (fun i => t i * rowValue (x.H i) v j) atTop (𝓝 (rowValue U v j)) := by
  apply ((h.H j).eval (factors_ne hv)).congr'
  exact Eventually.of_forall fun i => val_scalar _ _ _ (normal_val hv _ _ _ _)

theorem tau : Tendsto (fun i => |t i| * x.τ i) atTop
    (𝓝 (normV (cleared (nodeProduct x.D) ∘ U))) := by
  have hl : vlim (J+2*d a) (fun i j => cleared (nodeProduct x.D) (scalar (t i)*x.H i j))
      (cleared (nodeProduct x.D) ∘ U) := fun j => (h.H j).cleared_limit
  apply hl.norm.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [fun j => (x.H_clear i j).cleared_scale]
  exact normV_scale _ _

theorem decomposition (he : represents a x.Z₀ e) (j : Fin 3) :
    ∃ p : RPoly, p.natDegree ≤ 2*d a ∧ U j = embed p +
      partials x.D.z (fun r => ρ * resU x.D x.lam (e.D a x.lam) e.P r j) := by
  have ht := FracLim.partials_limit x.D.z (c := fun i r => t i*x.s i*x.hRes i r j)
    (C₀ := fun r => ρ * resU x.D x.lam (e.D a x.lam) e.P r j)
    (fun r => h.ratio.mul (hRes_limit he r j))
  have hg : ∀ i, RGrade (↑(2*d a:ℕ)) (scalar (t i)*x.H i j -
      partials x.D.z (fun r => t i*x.s i*x.hRes i r j)) := by
    intro i
    obtain ⟨p,hp,h₁⟩ := x.h_decomp i j
    rw [h₁,mul_add,scalar_partials]
    simp only [mul_assoc,add_sub_cancel_right]
    exact (show RGrade (↑(2*d a:ℕ)) (embed p) from ⟨p,grade_nat.mpr hp,rfl⟩).scale _
  obtain ⟨p,hp,hp'⟩ := RGrade.iff.mp (((h.Hfrac j).sub ht).poly_closed hg)
  exact ⟨p,hp,by rw [hp',sub_add_cancel]⟩

theorem nonzero (he : represents a x.Z₀ e) (hr : ρ ≠ 0) : U ≠ 0 := by
  obtain ⟨i,j,hj⟩ := residueWitness a J x.D x.lam e x.ha x.hd x.hl.1 x.hl.2.1 he.1
  obtain ⟨p,_,hp⟩ := h.decomposition he j
  have ht := (Res.of_val (Val.poly (x.D.z i) p)).add (partials_res x.hd.2.1
    (fun r => ρ * resU x.D x.lam (e.D a x.lam) e.P r j) i)
  rw [zero_add,← hp] at ht
  intro hz
  rw [hz,Pi.zero_apply] at ht
  exact mul_ne_zero hr hj (ht.unique (Res.of_val (Val.zero _)))

theorem polynomial (he : represents a x.Z₀ e) (hr : ρ = 0) :
    ∃ P : Row, rowBound (2*d a) P ∧ U = embed ∘ P := by
  choose P hp hv using h.decomposition he
  refine ⟨P,hp,funext fun j => ?_⟩
  simpa only [hr,zero_mul,show (fun _ : Fin J => (0:ℝ)) = 0 from rfl,
    partials_zero,add_zero,Function.comp_apply] using hv j

theorem tau_pos (hn : U ≠ 0) : 0 < normV (cleared (nodeProduct x.D) ∘ U) := by
  by_contra! hz
  have he := Dilation.normV_eq_zero.mp (le_antisymm hz (Dilation.normV_nonneg _))
  apply hn
  funext j
  obtain ⟨_,_,p,_,hp,_⟩ := h.H j
  have hh : cleared (nodeProduct x.D) (U j) = 0 := congrFun he j
  rw [cleared_eq hp] at hh
  rw [hh,map_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (embed_ne_zero.mpr (node_ne _))

end Scaled
end BadSequence
end CriticalFeedback.Reflection
