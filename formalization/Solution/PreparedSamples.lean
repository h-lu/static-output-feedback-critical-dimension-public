module

public import Solution.MovingLimits

/-! # Unit normalization of the two pairs of scaled parity rows -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n : ℕ} {Y : Vec n} {a b : ℝ}

theorem part_scale (π : ℕ) (c : ℝ) (Y : Vec n) :
    part π (scaleV (C c) Y) = scaleV (C c) (part π Y) := by
  funext i
  simp only [part,parity,scaleV,Function.comp_apply]
  split <;> simp

theorem scaleV_comm (p r : RPoly) (Y : Vec n) :
    scaleV p (scaleV r Y) = scaleV r (scaleV p Y) :=
  funext fun _ => mul_left_comm _ _ _

theorem scaleV_mul (p r : RPoly) (Y : Vec n) :
    scaleV p (scaleV r Y) = scaleV (p*r) Y := funext fun _ => (mul_assoc _ _ _).symm

@[simp] theorem scaleV_one (Y : Vec n) : scaleV 1 Y = Y := funext fun _ => one_mul _

@[simp] theorem scaleV_zero (Y : Vec n) : scaleV 0 Y = 0 := funext fun _ => zero_mul _

theorem unscaleV (ha : a ≠ 0) (Y : Vec n) :
    scaleV (C a⁻¹) (scaleV (C a) Y) = Y := by
  rw [scaleV_mul,← map_mul,inv_mul_cancel₀ ha,map_one,scaleV_one]

@[simp] theorem scaleV_zero_vec (p : RPoly) : scaleV p (0 : Vec n) = 0 :=
  funext fun _ => mul_zero _

theorem scaleV_eq_zero (ha : a ≠ 0) : scaleV (C a) Y = 0 ↔ Y = 0 := by
  refine ⟨fun h => ?_,fun h => by simp [h]⟩
  rw [← unscaleV ha Y,h,scaleV_zero_vec]

theorem parts_vec (Y : Vec n) :
    Y = sqV (part 0 Y) + scaleV X (sqV (part 1 Y)) := funext fun i => parts_eq (Y i)

namespace Move
variable {s : Lists} {q : ℝ} {x : Sample s}

theorem normalize_parities (hy : Y ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      normV (scaleV (C a) (part 0 (scaleV (C c) Y)))^2 +
      normV (scaleV (C b) (part 1 (scaleV (C c) Y)))^2 = 1 := by
  let A := normV (scaleV (C a) (part 0 Y))
  let B := normV (scaleV (C b) (part 1 Y))
  have hn : 0 < A^2+B^2 := by
    by_contra! h
    have hA : A = 0 := by nlinarith [sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A]
    apply hy
    rw [parts_vec Y,(scaleV_eq_zero ha).mp (normV_eq_zero.mp hA),
      (scaleV_eq_zero hb).mp (normV_eq_zero.mp hB)]
    funext i
    simp [sqV]
  let c := (Real.sqrt (A^2+B^2))⁻¹
  refine ⟨c,inv_ne_zero (Real.sqrt_pos.mpr hn).ne',?_⟩
  rw [part_scale,part_scale,scaleV_comm (C a),scaleV_comm (C b),
    normV_scale c,normV_scale c,mul_pow,mul_pow,← mul_add,sq_abs]
  change ((Real.sqrt (A^2+B^2))⁻¹)^2 * (A^2+B^2) = 1
  rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']

theorem prepare_one (hx : sampleAt s q x) (hq : validQ q) (hi : isometry (covector s q x))
    (hj : x.J ≠ 0) (hw : x.W ≠ 0) :
    ∃ y, sampleAt s q y ∧ prepared s q true y ∧ y.J = x.J ∧ y.W = x.W := by
  obtain ⟨a,ha,hf⟩ := normalize_parities (hx.F_ne hj) (pow_ne_zero (nA s) hq.delta)
    (pow_ne_zero (nB s) hq.delta)
  obtain ⟨b,hb,hg⟩ := normalize_parities (hx.G_ne hw) (pow_ne_zero (nD s) hq.delta)
    (pow_ne_zero (nC s) hq.delta)
  refine ⟨_,hx.rescale ha hb one_ne_zero one_ne_zero,⟨?_,?_⟩,?_,?_⟩
  · rw [hx.rescaledU ha hb];exact hi
  · exact ⟨hf,hg⟩
  · simp [rescale]
  simp [rescale]

theorem prepare_sequence {J W : RPoly} (hs : s.valid) (hq : validQ q) (hj : J ≠ 0)
    (hw : W ≠ 0) (h : simultaneous s q J W) :
    ∃ x, tendsTo s q J W x ∧ ∀ i, prepared s q true (x i) := by
  obtain ⟨x,⟨hx,hJ,hW⟩,hi⟩ := isometricNormalization _ _ _ _ hs hq hj hw h
  obtain ⟨φ,hφ,ht⟩ := eventually_strict ((hJ.coeffs.eventually_ne hj).and
    (hW.coeffs.eventually_ne hw))
  choose y hy hp hj' hw' using fun i => prepare_one (hx _) hq (hi _) (ht i).1 (ht i).2
  exact ⟨y,⟨hy,(hJ.along hφ.tendsto_atTop).congr (Eventually.of_forall fun i => (hj' i).symm),
    (hW.along hφ.tendsto_atTop).congr (Eventually.of_forall fun i => (hw' i).symm)⟩,hp⟩

end Move
end CriticalFeedback.Dilation
