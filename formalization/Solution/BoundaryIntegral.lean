module

public import Solution.BoundaryValues

/-! # The equality case of the semicircle estimate -/

public section
noncomputable section
open Polynomial Finset Filter Topology
namespace CriticalFeedback

variable {n : ℕ} {ι : Type} {l : Filter ι} {u : ι → RPoly} {p : RPoly}

theorem CoeffTendsto.in_grade [l.NeBot] (h : CoeffTendsto l u p)
    (hu : ∀ᶠ i in l, (u i).natDegree ≤ n) : Converges l n u p :=
  ⟨Dilation.grade_nat.mp (Dilation.grade.limit h (hu.mono fun _ h => Dilation.grade_nat.mpr h)),
    hu,h⟩

theorem Converges.linear (h : Converges l n u p) (F : RPoly →ₗ[ℝ] ℝ) :
    Tendsto (fun i => F (u i)) l (𝓝 (F p)) := by
  have he (g : RPoly) (hg : g.natDegree ≤ n) :
      F g = ∑ j ∈ range (n+1), g.coeff j * F (X^j) := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hg)]
    simp only [map_sum,C_mul',map_smul,smul_eq_mul]
  rw [he p h.1]
  apply (tendsto_finsetSum (f := fun j i => (u i).coeff j * F (X^j)) _
    (fun j _ => (h.coeffs j).mul_const _)).congr'
  exact h.2.1.mono fun _ hg => (he _ hg).symm

namespace Dilation

theorem square_sc (n : ℕ) : sc ((P n)^2) = sign n := by rw [sq,sc_pair,ite_eq_left rfl]

theorem boundary_remainder (hn : 0 < n) (hp : p.natDegree ≤ 2*n)
    (he : sc p = p.coeff (2*n) * sign n) :
    ∃ r : RPoly, r.natDegree ≤ 2*n-1 ∧ sc r = 0 ∧
      ∀ y, axis (P n) y = 0 → axis r y = axis p y := by
  let r := p - p.coeff (2*n) • (P n)^2
  refine ⟨r,?_,?_,?_⟩
  · have hh := subtract_top (k := 2*n-1) (f := p) (g := P n^2)
      (by omega) (by rw [natDegree_pow,P_degree];omega) ((P_shape n).1.pow _)
    rw [Nat.sub_add_cancel (by omega)] at hh
    exact hh
  · change scMap (p - p.coeff (2*n) • (P n)^2) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (he.trans (congrArg _ (square_sc n).symm))
  intro y hy
  change axisHom y (p - p.coeff (2*n) • (P n)^2) = axisHom y p
  change axisHom y (P n) = 0 at hy
  rw [map_sub,smul_eq_C_mul,map_mul,map_pow,hy,zero_pow (by decide),mul_zero,sub_zero]

theorem zeros_of_boundary (hn : 0 < n) (hp : p.natDegree ≤ 2*n)
    (he : sc p = p.coeff (2*n) * sign n)
    (h : ∀ y, (axis p y).im = 0 ∧ 0 ≤ (axis p y).re) :
    ∀ z : ℂ, (P n).eval₂ Complex.ofRealHom z = 0 → p.eval₂ Complex.ofRealHom z = 0 := by
  obtain ⟨r,hr,hs,hv⟩ := boundary_remainder hn hp he
  obtain ⟨y,w,_,hy,hz,hw⟩ := gaussianRule n hn
  rw [hw r hr] at hs
  have ht (i) : axis r (y i) = axis p (y i) := hv _ (hy i).2.2
  simp only [ht] at hs
  have hu := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hy i).2.1.le (h _).2)).mp hs
  intro z hz'
  obtain ⟨i,rfl⟩ := (hz z).mp hz'
  exact Complex.ext ((mul_eq_zero.mp (hu i (mem_univ _))).resolve_left (hy i).2.1.ne') (h _).1

end Dilation
end CriticalFeedback
