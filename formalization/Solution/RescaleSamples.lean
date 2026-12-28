module

public import Solution.CenterLists

/-! # Independent scalar changes of both generators and both targets -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k l : ℕ} {s : Lists} {x : Sample s} {q a b c d : ℝ}

theorem gradeV.scale {t : ℤ} {Y : Vec n} (h : gradeV t Y) (a : ℝ) :
    gradeV t (scaleV (C a) Y) := fun i => (h i).scale _

@[expose] def scaledRows (H : Generators n) (a b : ℝ) : Generators n :=
  ⟨scaleV (C a) H.F,scaleV (C b) H.G⟩

theorem paired.scale {H : Generators n} (h : paired k l H) (ha : a ≠ 0) (hb : b ≠ 0) :
    paired k l (scaledRows H a b) := by
  refine ⟨h.1.scale _,h.2.1.scale _,(frame_split_stack _ _).mpr fun v hf hg => ?_⟩
  have he := (coefficient_kernel (h.1.scale a) v).mp hf
  have hd := (coefficient_kernel (h.2.1.scale b) v).mp hg
  rw [scaleV_applyV] at he hd
  exact (frame_split_stack _ _).mp h.2.2 v
    ((coefficient_kernel h.1 _).mpr ((mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr ha)))
    ((coefficient_kernel h.2.1 _).mpr ((mul_eq_zero.mp hd).resolve_left (C_ne_zero.mpr hb)))

theorem step_scale (q : ℝ) (Y : Vec n) (i : ℕ) (a : ℝ) :
    step q (scaleV (C a) Y) i = scaleV (C a) (step q Y i) := by
  funext j
  simp [step,scaleV,dil,dilate,mul_comp]

theorem common_scale (H : Generators s.n) (q a b : ℝ) (Y : Vec s.n) :
    common s q (scaledRows H a b) Y =
      C (a^s.f * b^s.g) * common s q H Y := by
  let u (i : Fin s.n) := if i.val < s.f then a else if i.val < s.f+s.g then b else 1
  have he : ∏ i, u i = a^s.f * b^s.g := by
    let v (i : Fin (s.f+s.g+1)) := if i.val < s.f then a else if i.val < s.f+s.g then b else 1
    change ∏ i, v i = _
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_add]
    simp [v]
  rw [← he,map_prod,common,common,← det_mul_column]
  apply congrArg Matrix.det
  ext i j : 1
  simp only [of_apply,u,scaledRows,step_scale]
  split_ifs <;> simp [scaleV]

@[expose] def rescale (x : Sample s) (a b c d : ℝ) : Sample s :=
  ⟨scaledRows x.rows a b,x.σ/(a^s.f*b^s.g),a*x.α/c,b*x.β/d,C c*x.J,C d*x.W⟩

theorem sampleAt.rescaledU (hx : sampleAt s q x) (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℝ) :
    covector s q (rescale x a b c d) = covector s q x := by
  funext i
  have hh := hx.1.scale ha hb
  have ht := common_apply (x := rescale x a b c d) (q := q) hh.1 hh.2.1 (unitV i)
  have he := hx.apply (unitV i)
  rw [applyV_unitV] at ht he
  apply mul_left_cancel₀ (pow_ne_zero s.pow (X_ne_zero (R := ℝ)))
  rw [ht,he]
  simp only [rescale,common_scale,← mul_assoc,← map_mul,
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero s.f ha) (pow_ne_zero s.g hb))]

theorem sampleAt.rescale (hx : sampleAt s q x) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    sampleAt s q (rescale x a b c d) := by
  refine ⟨hx.1.scale ha hb,div_ne_zero hx.2.1 (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)),
    div_ne_zero (mul_ne_zero ha hx.2.2.1) hc,div_ne_zero (mul_ne_zero hb hx.2.2.2.1) hd,?_⟩
  dsimp only
  rw [hx.rescaledU ha hb]
  simp only [Dilation.rescale,scaledRows,step_scale,applyV_scaleV,hx.J,hx.W]
  constructor
  · rw [mul_left_comm _ (C c),← mul_assoc (C c),← mul_assoc (C c),← map_mul,mul_div_cancel₀ _ hc,map_mul]
    ring
  · rw [mul_left_comm _ (C d),← mul_assoc (C d),← mul_assoc (C d),← map_mul,mul_div_cancel₀ _ hd,map_mul]
    ring

end CriticalFeedback.Dilation
