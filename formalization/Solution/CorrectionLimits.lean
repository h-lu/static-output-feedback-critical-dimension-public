module

public import Solution.ScaledNormal

/-! # Convergence of both lists in the quadratic rescaling of the correction -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation (RGrade)
variable {a J : ℕ}

theorem scaled_dot {t : ℕ → ℝ} {u v : ℕ → Fin 3 → ℝ} {U V : Fin 3 → ℝ}
    (hu : ∀ j, Tendsto (fun i => t i * u i j) atTop (𝓝 (U j)))
    (hv : ∀ j, Tendsto (fun i => v i j) atTop (𝓝 (V j))) :
    Tendsto (fun i => t i * dot (u i) (v i)) atTop (𝓝 (dot U V)) := by
  simp only [dot,mul_sum,← mul_assoc]
  exact tendsto_finsetSum _ fun j _ => (hu j).mul (hv j)

theorem scaled_pole {t s p : ℕ → ℝ} {b ρ : ℝ}
    (hs : Tendsto (fun i => t i*s i) atTop (𝓝 ρ))
    (hp : Tendsto (fun i => t i*p i) atTop (𝓝 b)) (ξ z : ℝ) :
    Tendsto (fun i => (t i)^2 * (-s i * ξ * p i / z)) atTop (𝓝 (ρ * (-ξ * b / z))) := by
  apply (hs.mul (((hp.const_mul (-ξ)).div_const z))).congr'
  exact Eventually.of_forall fun i => by dsimp;ring

namespace BadSequence
variable {x : BadSequence a J} {t : ℕ → ℝ} {U : RRow} {ρ : ℝ} {e : Leading}

@[expose] def z1 (x : BadSequence a J) (i : ℕ) (r : Fin J) :=
  -x.s i*x.D.ξ r * dot (rowValue (x.H i) (x.lam*x.D.z r)) (x.Tr i r) / x.D.z r
@[expose] def z2 (x : BadSequence a J) (i : ℕ) (r : Fin J) :=
  -x.s i*x.D.ξ r * dot (rowValue (x.H i) (x.D.z r/x.lam)) (x.Lr i r) / x.D.z r

@[expose] def z1₀ (x : BadSequence a J) (e : Leading) (U : RRow) (r : Fin J) :=
  -x.D.ξ r * (e.D a x.lam).eval (x.D.z r / x.lam) *
    dot (rowValue U (x.lam*x.D.z r)) (evalRow e.P (x.D.z r)) / x.D.z r
@[expose] def z2₀ (x : BadSequence a J) (e : Leading) (U : RRow) (r : Fin J) :=
  -x.D.ξ r * (e.D a x.lam).eval (x.D.z r) *
    dot (rowValue U (x.D.z r / x.lam)) (evalRow e.P (x.lam*x.D.z r)) / x.D.z r

@[expose] def limitZ (x : BadSequence a J) (e : Leading) (U : RRow) :=
  twoLists x.D x.lam (x.z1₀ e U) (x.z2₀ e U)

theorem Z_eq (x : BadSequence a J) (i : ℕ) :
    x.Z i = twoLists x.D x.lam (x.z1 i) (x.z2 i) :=
  (finiteResidues a J x.D x.lam (x.s i) (x.c i) (x.Y i) x.ha x.hd x.hl.1
    (x.system_det i) (x.constant_det i)).2.2.2.1

theorem Z_clear (x : BadSequence a J) (i : ℕ) :
    clears (bothProduct x.D x.lam) (2*J) (x.Z i) := by
  rw [clears_iff,x.Z_eq]
  exact (twoLists_grade _ _ _ _).mono (by omega)

theorem dot_mul (U : Fin 3 → ℝ) (P : Row) (c x : ℝ) :
    dot U (fun j => c*(P j).eval x) = c * dot U (evalRow P x) := by
  simp only [dot,evalRow,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

namespace Scaled
variable (h : Scaled x t ρ U)
include h

theorem first_limit (he : represents a x.Z₀ e) (r : Fin J) :
    Tendsto (fun i => (t i)^2 * x.z1 i r) atTop (𝓝 (ρ*x.z1₀ e U r)) := by
  have ht := scaled_dot (t := t) (u := fun i => rowValue (x.H i) (x.lam*x.D.z r))
    (v := fun i => x.Tr i r) (U := rowValue U (x.lam*x.D.z r))
    (V := fun j => (e.D a x.lam).eval (x.D.z r/x.lam) * (e.P j).eval (x.D.z r))
    (h.values (fun l => ((x.hd.neg x.hl.1 r).trans (x.hd.pos l)).ne)) (leading_T he r)
  rw [dot_mul] at ht
  have hw := scaled_pole h.ratio ht (x.D.ξ r) (x.D.z r)
  rw [← mul_assoc (-x.D.ξ r)] at hw
  exact hw

theorem second_limit (he : represents a x.Z₀ e) (r : Fin J) :
    Tendsto (fun i => (t i)^2 * x.z2 i r) atTop (𝓝 (ρ*x.z2₀ e U r)) := by
  have ht := scaled_dot (t := t) (u := fun i => rowValue (x.H i) (x.D.z r/x.lam))
    (v := fun i => x.Lr i r) (U := rowValue U (x.D.z r/x.lam))
    (V := fun j => (e.D a x.lam).eval (x.D.z r) * (e.P j).eval (x.lam*x.D.z r))
    (h.values (fun l => ((x.hd.neg_div x.hl.1 r).trans (x.hd.pos l)).ne)) (leading_L he r)
  rw [dot_mul] at ht
  have hw := scaled_pole h.ratio ht (x.D.ξ r) (x.D.z r)
  rw [← mul_assoc (-x.D.ξ r)] at hw
  exact hw

theorem Z_limit (he : represents a x.Z₀ e) :
    RFConverges (bothProduct x.D x.lam) (2*J) (fun i => scalar ((t i)^2)*x.Z i)
      (scalar ρ * x.limitZ e U) := by
  apply FracLim.fixed _ (both_ne _ _) (fun i => (x.Z_clear i).scalar_mul _)
  simp only [x.Z_eq,limitZ,scalar_twoLists]
  simp only [twoLists]
  exact (FracLim.partials_limit _ (h.first_limit he)).add
    (FracLim.partials_limit _ (h.second_limit he))

end Scaled
end BadSequence
end CriticalFeedback.Reflection
