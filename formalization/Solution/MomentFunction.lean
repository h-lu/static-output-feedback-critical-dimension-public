module

public import Solution.ScalarLimit
public import Support.Charts

/-! # Positive linear functionals on the space of moment coordinates -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {F : Type} [Field F]

@[expose] def momMap (a : ℕ) (M : Moments F a) : Polynomial F →ₗ[F] F where
  toFun := applyMom a M
  map_add' p q := by simp [applyMom,mul_add,sum_add_distrib]
  map_smul' x p := by
    simp [applyMom,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mom_scale (a : ℕ) (M : Moments F a) (x : F) (p : Polynomial F) :
    applyMom a M (C x * p) = x * applyMom a M p := by
  rw [C_mul'];exact map_smul (momMap a M) x p

theorem sc_mom {p : RPoly} (hp : p.natDegree ≤ 40*d a) :
    applyMom a (fun i => sc (X^i.val)) p = sc p := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range,sc_sum]
  exact sum_congr rfl fun i _ => (mul_comm _ _).trans (sc_scale _ _).symm

theorem exists_positive (a : ℕ) : ∃ M, Positive a M := by
  refine ⟨fun i => sc (X^i.val),fun q hq hn => ?_⟩
  have he : negArg q ≠ 0 := fun h => hn (by rw [← negArg_negArg q,h];simp [negArg])
  rw [sc_mom (natDegree_mul_le.trans (by rw [negArg_degree];omega))]
  apply sc_positive (mul_ne_zero hn he)
  intro y
  change (axisHom y (q*q.comp (-X))).im = 0 ∧ 0 ≤ (axisHom y (q*q.comp (-X))).re
  rw [map_mul,axis_flip,Complex.mul_conj,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,Complex.normSq_nonneg _⟩

theorem moment_limit {M : ℕ → Moments ℝ a} {m : Moments ℝ a} {u : ℕ → RPoly} {q : RPoly}
    (hm : Tendsto M atTop (𝓝 m)) (hu : CoeffTendsto atTop u q) :
    Tendsto (fun i => applyMom a (M i) (u i)) atTop (𝓝 (applyMom a m q)) :=
  tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hm j).mul (hu j.val)

theorem negArg_limit {u : ℕ → RPoly} {q : RPoly} (h : CoeffTendsto atTop u q) :
    CoeffTendsto atTop (fun i => negArg (u i)) (negArg q) := by
  have he (p : RPoly) : negArg p = dilHom (-1) p := by simp [negArg,dilHom_def,dilate]
  intro j
  simp only [he,coeff_dilHom]
  exact tendsto_const_nhds.mul (h j)

theorem unit_counter {M : Moments ℝ a} (hm : ¬Positive a M) :
    ∃ q : RPoly, q.natDegree ≤ 10*d a ∧ coeffNorm q = 1 ∧ applyMom a M (q * negArg q) ≤ 0 := by
  unfold Positive at hm
  push Not at hm
  obtain ⟨q,hq,hn,he⟩ := hm
  let t := (coeffNorm q)⁻¹
  have ht : 0 < t := inv_pos.mpr (coeffNorm_pos hn)
  refine ⟨C t*q,(natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [coeffNorm_scale,abs_of_pos ht,inv_mul_cancel₀ (coeffNorm_pos hn).ne']
  rw [negArg_mul,show negArg (C t) = C t from C_comp, mul_mul_mul_comm,← map_mul,mom_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) he

theorem positive_open (a : ℕ) : IsOpen {M | Positive a M} := by
  apply isClosed_compl_iff.mp
  apply IsSeqClosed.isClosed
  intro M m hf hm
  choose u hu hn he using fun i => unit_counter (show ¬Positive a (M i) from hf i)
  obtain ⟨φ,q,hφ,hq⟩ := compact_poly u (fun i => grade_nat.mpr (hu i))
    zero_lt_one (fun i => (hn i).le)
  have hnorm : coeffNorm q = 1 := tendsto_nhds_unique (Converges.coeffNorm hq)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hn _).symm))
  have ht := moment_limit (hm.comp hφ.tendsto_atTop) (hq.coeffs.mul (negArg_limit hq.coeffs))
  change ¬Positive a m
  intro hp
  have hne : q ≠ 0 := fun h => zero_ne_one (by rw [← hnorm,h,coeffNorm_zero])
  exact (hp q hq.1 hne).not_ge (le_of_tendsto ht (Eventually.of_forall fun i => he _))

end CriticalFeedback.Reflection
