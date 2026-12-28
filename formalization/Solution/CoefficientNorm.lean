module

public import Solution.DerivativeSquare

/-! # Coefficient norm and compactness for arrays in fixed grades -/
public section
noncomputable section
open Finset Polynomial Filter Topology
namespace CriticalFeedback

variable {ι κ : Type} {l : Filter ι} {r : Filter κ} {p : RPoly} {u : ι → RPoly} {d : ℕ}

theorem CoeffTendsto.along (h : CoeffTendsto l u p) {f : κ → ι} (hf : Tendsto f r l) :
    CoeffTendsto r (fun i => u (f i)) p := fun j => (h j).comp hf

theorem Converges.along (h : Converges l d u p) {f : κ → ι} (hf : Tendsto f r l) :
    Converges r d (fun i => u (f i)) p :=
  ⟨h.1,hf.eventually h.2.1,h.coeffs.along hf⟩

theorem Converges.congr {v : ι → RPoly} (h : Converges l d u p) (e : u =ᶠ[l] v) :
    Converges l d v p :=
  ⟨h.1,by filter_upwards [h.2.1,e] with i hi he;exact he ▸ hi,h.coeffs.congr e⟩

namespace Dilation

theorem coeffNorm_nonneg (p : RPoly) : 0 ≤ coeffNorm p := Real.sqrt_nonneg _

@[simp] theorem coeffNorm_zero : coeffNorm 0 = 0 := by simp [coeffNorm]

@[simp] theorem coeffNorm_eq_zero : coeffNorm p = 0 ↔ p = 0 :=
  ⟨fun h => by_contra fun hp => (coeffNorm_pos hp).ne' h,fun h => h ▸ coeffNorm_zero⟩

theorem coeffNorm_scale (z : ℝ) (p : RPoly) : coeffNorm (C z * p) = |z| * coeffNorm p := by
  apply (sq_eq_sq₀ (coeffNorm_nonneg _) (mul_nonneg (abs_nonneg _) (coeffNorm_nonneg _))).mp
  rw [coeffNorm_sq (natDegree_C_mul_le z p),mul_pow,sq_abs,coeffNorm_sq le_rfl,coeffDot_scale]

theorem coeff_le_norm (p : RPoly) (j : ℕ) : |p.coeff j| ≤ coeffNorm p := by
  by_cases h : j ≤ p.natDegree
  · apply le_of_sq_le_sq _ (coeffNorm_nonneg p)
    rw [sq_abs,coeffNorm_sq le_rfl,sq]
    exact single_le_sum (f := fun k => p.coeff k*p.coeff k) (fun _ _ => mul_self_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le h))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),abs_zero]
  exact coeffNorm_nonneg _

theorem coeffs_of_close {x : ι → ℝ} (hx : Tendsto x l (𝓝 0))
    (h : ∀ i, coeffNorm (u i - p) ≤ x i) : CoeffTendsto l u p := by
  intro j
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ hx
  intro i
  rw [Real.dist_eq,← coeff_sub]
  exact (coeff_le_norm _ _).trans (h i)

theorem compact_array [Countable ι] (d : ι → ℕ) (u : ℕ → ι → RPoly)
    (hd : ∀ n j, grade (d j) (u n j)) {B : ℝ} (hb : 0 < B) (h : ∀ n j, coeffNorm (u n j) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (v : ι → RPoly), StrictMono ψ ∧
      ∀ j, PolyLimit (d j) (fun i => u (ψ i) j) (v j) := by
  obtain ⟨ψ,v,hψ,hv⟩ := compact_coefficients d (fun n j => C B⁻¹ * u n j)
    (fun n j => grade_nat.mp ((hd n j).scale _)) (by
      intro n j
      rw [← coeffNorm_sq (grade_nat.mp ((hd n j).scale _)),coeffNorm_scale,abs_of_pos (inv_pos.mpr hb)]
      have ht : B⁻¹ * coeffNorm (u n j) ≤ 1 := by
        rw [inv_mul_le_iff₀ hb,mul_one];exact h n j
      nlinarith [mul_nonneg (inv_pos.mpr hb).le (coeffNorm_nonneg (u n j))])
  refine ⟨ψ,fun j => C B * v j,hψ,fun j => ⟨(natDegree_C_mul_le _ _).trans (hv j).1,
    Eventually.of_forall fun i => grade_nat.mp (hd _ _),?_⟩⟩
  apply ((hv j).coeffs.C_mul (tendsto_const_nhds (x := B))).congr
  exact Eventually.of_forall fun i => by dsimp only;rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hb.ne',map_one,one_mul]

theorem compact_poly (u : ℕ → RPoly) (hd : ∀ n, grade d (u n))
    {B : ℝ} (hb : 0 < B) (h : ∀ n, coeffNorm (u n) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (v : RPoly), StrictMono ψ ∧ PolyLimit d (fun i => u (ψ i)) v := by
  obtain ⟨ψ,v,hψ,hv⟩ := compact_array (fun _ : Unit => d) (fun n _ => u n)
    (fun n _ => hd n) hb (fun n _ => h n)
  exact ⟨ψ,v (),hψ,hv ()⟩

end Dilation
end CriticalFeedback
