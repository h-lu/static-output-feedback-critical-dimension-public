module

public import Solution.Lowering

/-! # Sequential compactness of the normalized core and coefficient continuity -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a n : ℕ} {e : Grades} {x : ℕ → Core} {x₀ : Core} {l : ℕ → ℝ} {lam : ℝ}
  {p : ℕ → RPoly} {p₀ : RPoly}

theorem unit_poly_limit (hp : PolyLimit n p p₀) (hn : ∀ᶠ i in atTop, coeffNorm (p i) = 1) :
    coeffNorm p₀ = 1 :=
  tendsto_nhds_unique (Converges.coeffNorm hp) (tendsto_const_nhds.congr' (hn.mono fun _ hi => hi.symm))

theorem reflect_norm (h : p₀.natDegree ≤ n) : coeffNorm (reflect n p₀) = coeffNorm p₀ :=
  (sq_eq_sq₀ (coeffNorm_nonneg _) (coeffNorm_nonneg _)).mp (reflect_norm_sq (grade_nat.mpr h))

theorem compact_core (h : ∀ i, (x i).ok e) :
    ∃ (φ : ℕ → ℕ) (X₀ : Core), StrictMono φ ∧ coreLimit e (x ∘ φ) X₀ := by
  obtain ⟨φ,H,hφ,hH⟩ := compact_poly (fun i => (x i).h)
    (fun i => grade_nat.mpr (h i).1) zero_lt_one (fun i => by
      nlinarith [(h i).2.2.1,sq_nonneg (coeffNorm (x i).k)])
  obtain ⟨ψ,K,hψ,hK⟩ := compact_poly (fun i => (x (φ i)).k)
    (fun i => grade_nat.mpr (h _).2.1) zero_lt_one (fun i => by
      nlinarith [(h (φ i)).2.2.1,sq_nonneg (coeffNorm (x (φ i)).h)])
  obtain ⟨θ,C₀,hθ,hC⟩ := compact_poly (fun i => (x (φ (ψ i))).c)
    (fun i => grade_nat.mpr (h _).c_bound) zero_lt_one (fun i => (h _).2.2.2.2.1.le)
  obtain ⟨σ,W,hσ,hW⟩ := compact_poly (fun i => (x (φ (ψ (θ i)))).w)
    (fun i => grade_nat.mpr (h _).w_bound) zero_lt_one (fun i => (h _).2.2.2.2.2.2.le)
  exact ⟨_,⟨H,K,C₀,W⟩,hφ.comp (hψ.comp (hθ.comp hσ)),hH.along (hψ.comp (hθ.comp hσ)).tendsto_atTop,
    hK.along (hθ.comp hσ).tendsto_atTop,hC.along hσ.tendsto_atTop,hW⟩

theorem coreLimit.along (h : coreLimit e x x₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    coreLimit e (x ∘ φ) x₀ :=
  ⟨h.1.along hφ,h.2.1.along hφ,h.2.2.1.along hφ,h.2.2.2.along hφ⟩

theorem coreLimit.closed (h : coreLimit e x x₀) (hx : ∀ᶠ i in atTop, (x i).ok e) : x₀.ok e := by
  have ht := ((Converges.coeffNorm h.1).pow 2).add ((Converges.coeffNorm h.2.1).pow 2)
  exact ⟨h.1.1,h.2.1.1,tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (hx.mono fun _ hi => hi.2.2.1.symm)),h.2.2.1.1,
    unit_poly_limit h.2.2.1 (hx.mono fun _ hi => hi.2.2.2.2.1),h.2.2.2.1,
    unit_poly_limit h.2.2.2 (hx.mono fun _ hi => hi.2.2.2.2.2.2)⟩

theorem dilated_limit (h : PolyLimit n p p₀) (hl : Tendsto l atTop (𝓝 lam)) :
    PolyLimit n (fun i => dilate (l i) (p i)) (dilate lam p₀) :=
  (dilate_limit hl h.coeffs).in_grade (h.2.1.mono fun _ hi => (dil_degree _ _).trans hi)

theorem coreLimit.D (h : coreLimit e x x₀) (ha : 1 ≤ a) (hx : ∀ᶠ i in atTop, (x i).ok e)
    (hl : Tendsto l atTop (𝓝 lam)) :
    PolyLimit (e.M a) (fun i => (x i).D a (l i)) (x₀.D a lam) :=
  (((CoeffTendsto.const _ (A a)).mul (dilate_limit hl h.1.coeffs)).add
    ((CoeffTendsto.const _ (B a)).mul (dilate_limit hl h.2.1.coeffs))).in_grade
    (hx.mono fun _ hi => hi.D_bound ha _)

theorem coreLimit.Y (h : coreLimit e x x₀) (ha : 1 ≤ a) (hx : ∀ᶠ i in atTop, (x i).ok e)
    (hl : Tendsto l atTop (𝓝 lam)) :
    PolyLimit (e.M a-1) (fun i => (x i).Y a (l i)) (x₀.Y a lam) :=
  (((CoeffTendsto.const _ (Q a)).mul (dilate_limit hl h.1.coeffs)).sub
    ((CoeffTendsto.const _ (E a)).mul (dilate_limit hl h.2.1.coeffs))).in_grade
    (hx.mono fun _ hi => hi.Y_bound ha _)

theorem coreLimit.H (h : coreLimit e x x₀) (ha : 1 ≤ a) (hx : ∀ᶠ i in atTop, (x i).ok e)
    (hl : Tendsto l atTop (𝓝 lam)) :
    PolyLimit (e.g+e.M a+e.M a) (fun i => (x i).H e a (l i)) (x₀.H e a lam) := by
  have hd := (h.D ha hx hl).reflect
  exact (h.2.2.1.reflect.prod hd).prod (dilated_limit hd hl)

end CriticalFeedback.Reflection
