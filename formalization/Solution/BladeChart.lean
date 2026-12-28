module

public import Solution.FractionLimit
public import Solution.StackGrades

/-! # Ratios of ordered minors at a surviving pivot -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

variable {N m k : ℕ} {w : Blade N m} {u : ℕ → Blade N m} {r : Fin m → Fin N}
  {Y : Mat RF N m} {a : RPoly}

@[expose] def inChart (w : Blade N m) (r : Fin m → Fin N) : Mat RF N m :=
  Matrix.of fun i j => (embed (w r))⁻¹ * embed (w (Function.update r j i))

theorem represents.pivot (h : represents w a Y) (hr : w r ≠ 0) :
    (Y.submatrix r id).det ≠ 0 :=
  right_ne_zero_of_mul (by rw [← h];exact embed_ne_zero.mpr hr)

theorem represents.chart (h : represents w a Y) (hr : w r ≠ 0) :
    inChart w r = normalizedBasis Y r := by
  have ha := left_ne_zero_of_mul (show embed a * (Y.submatrix r id).det ≠ 0 by
    rw [← h];exact embed_ne_zero.mpr hr)
  apply Matrix.ext
  intro i j
  rw [inChart,of_apply,normalizedBasis_entry (h.pivot hr),h,h,mul_inv,← mul_assoc,
    mul_right_comm _ _ (embed a),inv_mul_cancel₀ ha,one_mul]

theorem represents.chart_rows (h : represents w a Y) (hr : w r ≠ 0) :
    (inChart w r).submatrix r id = 1 := by
  rw [h.chart hr]
  exact normalizedBasis_rows (h.pivot hr)

theorem represents.chart_span (h : represents w a Y) (hr : w r ≠ 0) :
    spanCols (inChart w r) = spanCols Y := by
  rw [h.chart hr]
  exact normalizedBasis_span (h.pivot hr)

theorem represents.normal (h : represents w a Y) (hr : w r ≠ 0) :
    represents w (w r) (inChart w r) := by
  intro I
  rw [h.chart hr,normalizedBasis,det_submatrix_mul,det_nonsing_inv,Ring.inverse_eq_inv,
    h,h,← mul_assoc,mul_inv_cancel_right₀ (h.pivot hr)]

theorem scaled_rep (A : Mat RPoly N m) :
    represents (scaledBlade (blade A)) (C (mass (blade A))⁻¹) (A.map embed) := by
  intro I
  rw [scaledBlade,map_mul,embed_blade]

theorem bladeLim.chart_map (h : bladeLim k u w) (hr : w r ≠ 0)
    (f : RF →+* RF) (hf : ∀ a, f (algebraMap ℝ RF a) = algebraMap ℝ RF a)
    (i : Fin N) (j : Fin m) :
    FracLim atTop (fun n => f (inChart (u n) r i j)) (f (inChart w r i j)) := by
  simp only [inChart,of_apply,map_mul,map_inv₀]
  exact ((FracLim.map_poly f hf (h r)).inv
    ((map_ne_zero_iff f f.injective).mpr (embed_ne_zero.mpr hr))).mul
      (FracLim.map_poly f hf (h _))

theorem bladeLim.chart (h : bladeLim k u w) (hr : w r ≠ 0) (i : Fin N) (j : Fin m) :
    FracLim atTop (fun n => inChart (u n) r i j) (inChart w r i j) :=
  h.chart_map hr (RingHom.id RF) (fun _ => rfl) i j

theorem bladeLim.normalize (h : bladeLim k u w) (hr : w r ≠ 0)
    (hu : ∀ n, ∃ a Y, represents (u n) a Y) :
    (inChart w r).submatrix r id = 1 ∧ represents w (w r) (inChart w r) := by
  have he : ∀ᶠ n in atTop, (inChart (u n) r).submatrix r id = 1 ∧
      represents (u n) (u n r) (inChart (u n) r) := by
    filter_upwards [(h r).coeffs.eventually_ne hr] with n hn
    obtain ⟨a,Y,hy⟩ := hu n
    exact ⟨hy.chart_rows hn,hy.normal hn⟩
  constructor
  · apply Matrix.ext
    intro i j
    apply (h.chart hr (r i) j).eq (FracLim.const atTop _)
    exact he.mono fun _ hn => congrFun (congrFun hn.1 i) j
  intro I
  apply (FracLim.polynomial (h I).coeffs).eq ((FracLim.polynomial (h r).coeffs).mul
    (FracLim.det (Y := fun n => (inChart (u n) r).submatrix I id) fun i j => h.chart hr (I i) j))
  exact he.mono fun _ hn => hn.2 I

end CriticalFeedback.Dilation
