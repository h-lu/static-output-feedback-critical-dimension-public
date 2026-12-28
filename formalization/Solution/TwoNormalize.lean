module

public import Solution.TwoOperator

/-! # Normalizing the pair and the tuple without changing incidence -/

public section
noncomputable section
open Polynomial

namespace CriticalFeedback
variable {d k ℓ : ℕ} {f g : RPoly}

theorem coeffDot_nonneg (d : ℕ) (f : RPoly) : 0 ≤ coeffDot d f f :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem coeffDot_pos (hd : f.natDegree ≤ d) (hf : f ≠ 0) : 0 < coeffDot d f f := by
  apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
  refine ⟨f.natDegree,Finset.mem_range.mpr (by omega),?_⟩
  rw [coeff_natDegree]
  exact mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hf)

theorem coeffDot_comm (d : ℕ) (f g : RPoly) : coeffDot d f g = coeffDot d g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem coeffDot_combo (d : ℕ) (a b : ℝ) (f g p : RPoly) :
    coeffDot d (C a * f + C b * g) p = a * coeffDot d f p + b * coeffDot d g p := by
  simp only [coeffDot,coeff_add,coeff_C_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem independent_of_dot (hf : coeffDot k f f = 1) (hg : coeffDot k g g = 1)
    (he : coeffDot k f g = 0) : Independent f g := by
  intro a b h
  have ht (p : RPoly) : a * coeffDot k f p + b * coeffDot k g p = 0 := by
    rw [← coeffDot_combo,h]
    simp [coeffDot]
  exact ⟨by simpa [coeffDot_comm k g f,he,hf] using ht f,by simpa [hg,he] using ht g⟩

theorem coeffDot_scale (d : ℕ) (z : ℝ) (f : RPoly) :
    coeffDot d (C z * f) (C z * f) = z^2 * coeffDot d f f := by
  simp only [coeffDot,coeff_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem scale_tuple {h : Fin ℓ → RPoly} (hh : h ≠ 0) (hd : ∀ i, (h i).natDegree ≤ d) :
    ∃ z : ℝ, z ≠ 0 ∧ (∑ i, coeffDot d (C z * h i) (C z * h i)) = 1 := by
  let s := ∑ i, coeffDot d (h i) (h i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  have hs : 0 < s := Finset.sum_pos' (fun j _ => coeffDot_nonneg d _)
    ⟨i,Finset.mem_univ _,coeffDot_pos (hd _) hi⟩
  refine ⟨(Real.sqrt s)⁻¹,inv_ne_zero (Real.sqrt_pos.mpr hs).ne',?_⟩
  simp only [coeffDot_scale,← Finset.mul_sum,inv_pow,Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

theorem tuple_ne_of_dot {h : Fin ℓ → RPoly} (hh : (∑ i, coeffDot d (h i) (h i)) = 1) :
    h ≠ 0 := by
  rintro rfl
  simp [coeffDot] at hh

namespace Two
variable {L : RPoly → RPoly}

theorem Operator.bracket_change (hl : Operator d L) (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (a b c e : ℝ) :
    bracket L (C a * f + C b * g) (C c * f + C e * g) =
      C (a*e-c*b) * bracket L f g := by
  rw [bracket,bracket,hl.2.1 _ _ hf hg,hl.2.1 _ _ hf hg]
  simp only [map_sub,map_mul]
  ring

theorem Operator.change (hl : Operator d L) {h : Fin ℓ → RPoly} (ha : Data d k h f g)
    (z : ℝ) (D : Mat ℝ 2 2) :
    alternating L (fun i => C z * h i)
      (C (D 0 0) * f + C (D 1 0) * g) (C (D 0 1) * f + C (D 1 1) * g) =
        C (z^2 * D.det) * alternating L h f g := by
  obtain ⟨_,hk,hf,hg,_,_,hd⟩ := ha
  rw [alternating,alternating,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdeg := hd i
  have he (a b : ℝ) : C z * h i * (C a * f + C b * g) =
      C (z*a) * (h i*f) + C (z*b) * (h i*g) := by
    rw [map_mul,map_mul]
    ring
  rw [he,he,hl.bracket_change (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)),Matrix.det_fin_two]
  congr 2
  ring

theorem normalizeTuple : NormalizeTuple := by
  intro d k ℓ h f g L hl ha
  obtain ⟨D,hD,hu,hv,hi,hd₁,hd₂,hd₃⟩ :=
    orthonormal_pair ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1
  obtain ⟨z,hz,he⟩ := scale_tuple ha.2.2.2.2.2.1 ha.2.2.2.2.2.2
  refine ⟨fun i => C z * h i,_,_,z^2 * D.det,?_,mul_ne_zero (pow_ne_zero _ hz) hD,
    hl.change ha z D⟩
  exact ⟨⟨ha.1,ha.2.1,hu,hv,hi,tuple_ne_of_dot he,
    fun i => (natDegree_C_mul_le _ _).trans (ha.2.2.2.2.2.2 i)⟩,hd₁,hd₂,hd₃,he⟩

end Two
end CriticalFeedback
