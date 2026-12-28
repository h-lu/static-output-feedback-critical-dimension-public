module

public import Solution.VectorNorm

/-! # Normalizing the two specified coefficients and the norm of the second row -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k : ℕ} {q : ℝ} {s : Lists} {x : Sample s} {d : Size}

@[simp] theorem step_zeroV (q : ℝ) (k : ℕ) : step q (0 : Vec n) k = 0 := by
  funext i
  simp [step,dil,dilate]

@[simp] theorem applyV_zero (Y : Vec n) : applyV Y 0 = 0 := by simp [applyV]

theorem sampleAt.F_ne (hx : sampleAt s q x) (h : x.J ≠ 0) : x.rows.F ≠ 0 := by
  intro hz
  have he := hx.J
  rw [hz,step_zeroV,applyV_zero] at he
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hx.2.2.1) (pow_ne_zero _ X_ne_zero)) h he.symm

theorem sampleAt.G_ne (hx : sampleAt s q x) (h : x.W ≠ 0) : x.rows.G ≠ 0 := by
  intro hz
  have he := hx.W
  rw [hz,step_zeroV,applyV_zero] at he
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hx.2.2.2.1) (pow_ne_zero _ X_ne_zero)) h he.symm

theorem mono_limit {u : ℕ → RPoly} (h : PolyLimit n u (P k)) :
    PolyLimit n (fun i => C ((u i).coeff k)⁻¹ * u i) (P k) := by
  have ht := h.coeffs k
  rw [P_top] at ht
  refine ⟨h.1,h.2.1.mono (fun i hi => (natDegree_C_mul_le _ _).trans hi),?_⟩
  have he := h.coeffs.C_mul (ht.inv₀ one_ne_zero)
  rw [inv_one,map_one,one_mul] at he
  exact he

theorem nonzero_tail {ι : Type} {l : Filter ι} {f : ι → RPoly} {P : RPoly}
    (h : CoeffTendsto l f P) (hk : P.coeff k = 1) : ∀ᶠ i in l, (f i).coeff k ≠ 0 :=
  (h k).eventually_ne (by rw [hk];exact one_ne_zero)

theorem eventually_strict {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, p (φ i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨fun i => N+i,fun _ _ hi => Nat.add_lt_add_left hi _,fun i => hN _ (Nat.le_add_right N i)⟩

namespace Centered

theorem centerNormalization : CenterNormalization := by
  intro d hd _ q hq ha
  let s := layout d
  obtain ⟨x,⟨hx,hj,hw⟩,hi⟩ := isometricNormalization s q _ _ (valid hd) hq
    (P_shape _).1.ne_zero (P_shape _).1.ne_zero ha
  obtain ⟨φ,hφ,ht⟩ := eventually_strict ((nonzero_tail hj.coeffs (P_top _)).and
    (nonzero_tail hw.coeffs (P_top _)))
  let b i := (normV (x (φ i)).rows.G)⁻¹
  let c i := ((x (φ i)).J.coeff (top d))⁻¹
  let e i := ((x (φ i)).W.coeff (d.L-d.e))⁻¹
  have hb (i) : b i ≠ 0 := by
    have hn : (x (φ i)).W ≠ 0 := fun h => (ht i).2 (by rw [h,coeff_zero])
    exact inv_ne_zero (mt normV_eq_zero.mp ((hx _).G_ne hn))
  refine ⟨fun i => rescale (x (φ i)) 1 (b i) (c i) (e i),⟨?_,?_,?_⟩,?_⟩
  · exact fun i => (hx _).rescale one_ne_zero (hb i) (inv_ne_zero (ht i).1)
      (inv_ne_zero (ht i).2)
  · exact mono_limit (hj.along hφ.tendsto_atTop)
  · exact mono_limit (hw.along hφ.tendsto_atTop)
  intro i
  rw [(hx _).rescaledU one_ne_zero (hb i)]
  refine ⟨hi _,?_,?_,?_⟩
  · change normV (scaleV (C (b i)) (x (φ i)).rows.G) = 1
    unfold b
    rw [normV_scale,abs_inv,abs_of_nonneg (normV_nonneg _)]
    exact inv_mul_cancel₀ (fun h => hb i (by simp [b,h]))
  · simp only [rescale,c,coeff_C_mul,inv_mul_cancel₀ (ht i).1]
  · simp only [rescale,e,coeff_C_mul,inv_mul_cancel₀ (ht i).2]

end Centered
end CriticalFeedback.Dilation
