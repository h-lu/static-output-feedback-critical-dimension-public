module

public import Solution.CoreBox

/-! # Bounds uniform in the core and the first dilation parameter -/
public section
noncomputable section
open Polynomial Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {e : Grades} {a : ℕ}

theorem uniformCore : UniformCore := by
  intro a e ha hg
  have hd : CoreBox.ContinuousValue (fun x : CoreBox e => coeffNorm (x.v.D a x.lam)) :=
    fun x _ h ht => Converges.coeffNorm (h.D ha (Eventually.of_forall fun i => (x i).core) ht)
  have hy : CoreBox.ContinuousValue (fun x : CoreBox e => coeffNorm (x.v.Y a x.lam)) :=
    fun x _ h ht => Converges.coeffNorm (h.Y ha (Eventually.of_forall fun i => (x i).core) ht)
  have hu : CoreBox.ContinuousValue (fun x : CoreBox e =>
      coeffNorm (truncation e.gap (x.v.barD e a x.lam))) := by
    intro x _ h ht
    have hh := h.D ha (Eventually.of_forall fun i => (x i).core) ht
    exact Converges.coeffNorm (trunc_limit hh.reflect.coeffs _)
  obtain ⟨c,B,hc,hB,hd⟩ := hd.bounds (fun x => coeffNorm_pos (x.core.DY_ne ha hg x.ne).1)
  obtain ⟨d,F,hd',_,hy⟩ := hy.bounds (fun x => coeffNorm_pos (x.core.DY_ne ha hg x.ne).2)
  obtain ⟨b,_,hb,_,hu⟩ := hu.bounds (fun x => coeffNorm_pos (x.core.low_nonzero ha hg x.ne))
  refine ⟨min (min c d) (min b (b^2)),max B F,by positivity,hB.trans_le (le_max_left _ _),?_⟩
  intro lam hl x hx
  let z : CoreBox e := ⟨x,lam,hx,hl.le⟩
  refine ⟨(min_le_of_left_le (min_le_left _ _)).trans (hd z).1,(hd z).2.trans (le_max_left _ _),
    (min_le_of_left_le (min_le_right _ _)).trans (hy z).1,(hy z).2.trans (le_max_right _ _),
    (min_le_of_right_le (min_le_left _ _)).trans (hu z).1,?_⟩
  intro ρ hρ hρ'
  refine le_trans ?_ (hx.lower_T hρ.le hρ'.le a lam)
  exact mul_le_mul_of_nonneg_right ((min_le_of_right_le (min_le_right _ _)).trans
    (pow_le_pow_left₀ hb.le (hu z).1 2)) (by positivity)

theorem uniform_H (ha : 1 ≤ a) (e : Grades) :
    ∃ B : ℝ, 0 < B ∧ ∀ lam : ℝ, |lam+1| ≤ 1/2 → ∀ x : Core, x.ok e →
      coeffNorm (x.H e a lam) ≤ B := by
  have hu : CoreBox.ContinuousValue (fun x : CoreBox e => coeffNorm (x.v.H e a x.lam)) :=
    fun x _ h ht => Converges.coeffNorm (h.H ha (Eventually.of_forall fun i => (x i).core) ht)
  obtain ⟨B,hB,h⟩ := hu.upper
  exact ⟨B,hB,fun lam hl x hx => h ⟨x,lam,hx,hl⟩⟩

end CriticalFeedback.Reflection
