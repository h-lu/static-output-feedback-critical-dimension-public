module

public import Solution.RescaleSamples

/-! # Norms and coefficientwise limits of polynomial rows -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n d : ℕ} {Y U : Vec n} {u v : ℕ → Vec n}

theorem normV_sq (Y : Vec n) : normV Y ^ 2 = ∑ i, coeffNorm (Y i)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem normV_nonneg (Y : Vec n) : 0 ≤ normV Y := Real.sqrt_nonneg _

theorem coeffNorm_le_normV (Y : Vec n) (i : Fin n) : coeffNorm (Y i) ≤ normV Y := by
  apply le_of_sq_le_sq _ (normV_nonneg _)
  rw [normV_sq]
  exact single_le_sum (f := fun j => coeffNorm (Y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

@[simp] theorem normV_zero : normV (0 : Vec n) = 0 := by simp [normV]

@[simp] theorem normV_eq_zero : normV Y = 0 ↔ Y = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,normV_zero]⟩
  funext i
  exact coeffNorm_eq_zero.mp (le_antisymm ((coeffNorm_le_normV _ _).trans_eq h) (coeffNorm_nonneg _))

theorem normV_scale (a : ℝ) (Y : Vec n) : normV (scaleV (C a) Y) = |a| * normV Y := by
  apply (sq_eq_sq₀ (normV_nonneg _) (mul_nonneg (abs_nonneg _) (normV_nonneg _))).mp
  simp only [normV_sq,mul_pow,scaleV,coeffNorm_scale,mul_sum]

theorem isometry.norm (h : isometry U) (i : Fin n) : coeffNorm (U i) = 1 := by
  let e : Fin n → ℝ := fun j => if i = j then 1 else 0
  have he : constV e = unitV i := by
    funext j
    simp [e,constV,unitV,apply_ite C]
  have hi := h e
  rw [he,applyV_unitV] at hi
  apply (sq_eq_sq₀ (coeffNorm_nonneg _) zero_le_one).mp
  simpa [e,ite_pow] using hi

theorem vlim.along {φ : ℕ → ℕ} (hu : vlim d u U) (hφ : StrictMono φ) :
    vlim d (fun i => u (φ i)) U := fun j => (hu j).along hφ.tendsto_atTop

theorem vlim.grade (hu : vlim d u U) : gradeV d U := gradeV_nat.mpr fun i => (hu i).1

theorem vlim.eventually (hu : vlim d u U) : ∀ᶠ i in atTop, gradeV d (u i) :=
  eventually_all.mpr fun j => (hu j).2.1.mono fun _ => grade_nat.mpr

theorem vlim.norm (hu : vlim d u U) :
    Tendsto (fun i => normV (u i)) atTop (𝓝 (normV U)) :=
  (tendsto_finsetSum _ fun j _ => (Converges.coeffNorm (hu j)).pow 2).sqrt

theorem vlim.apply {e : ℕ} (hu : vlim d u U) (hv : vlim e v Y) :
    PolyLimit (d+e) (fun i => applyV (u i) (v i)) (applyV U Y) := by
  apply CoeffTendsto.in_grade
  · exact CoeffTendsto.sum (fun i _ => (hu i).coeffs.mul (hv i).coeffs)
  filter_upwards [hu.eventually,hv.eventually] with i hi hj
  rw [← grade_nat,Nat.cast_add]
  exact hi.apply hj

theorem vlim.const (h : gradeV d U) : vlim d (fun _ => U) U :=
  fun j => ⟨grade_nat.mp (h j),Eventually.of_forall fun _ => grade_nat.mp (h j),
    CoeffTendsto.const _ _⟩

theorem vlim.isometry (hu : vlim d u U) (h : ∀ i, isometry (u i)) : isometry U := by
  intro x
  have hx : gradeV (↑(0:ℕ)) (constV x) := grade_constV x
  exact tendsto_nhds_unique
    ((Converges.coeffNorm (hu.apply (vlim.const hx))).pow 2)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i x).symm))

theorem vlim.reflect (hu : vlim d u U) :
    vlim d (fun i => Polynomial.reflect d ∘ u i) (Polynomial.reflect d ∘ U) :=
  fun j => (hu j).reflect

theorem normV_compact {B : ℝ} (hb : 0 < B) (hd : ∀ i, gradeV d (u i))
    (h : ∀ i, normV (u i) ≤ B) :
    ∃ (φ : ℕ → ℕ) (U : Vec n), StrictMono φ ∧ vlim d (fun i => u (φ i)) U :=
  compact_array (fun _ => d) u hd hb fun i j => (coeffNorm_le_normV (u i) j).trans (h i)

theorem isometry_compact (hd : ∀ i, gradeV d (u i)) (h : ∀ i, isometry (u i)) :
    ∃ (φ : ℕ → ℕ) (U : Vec n), StrictMono φ ∧ vlim d (fun i => u (φ i)) U :=
  compact_array (fun _ => d) u hd zero_lt_one fun i j => ((h i).norm j).le

end CriticalFeedback.Dilation
