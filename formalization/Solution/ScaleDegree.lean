module

public import Solution.SmallRoots
public import Solution.Triangular

/-! # The leading and penultimate coefficients of the limiting determinant -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {c D p : RPoly} {b u : ℝ} {k n : ℕ}

theorem unitScale_cross (t : ℝ) (q : RPoly) (hk : n ≤ k) :
    (unitScale t q).coeff k * q.coeff n =
      t^(k-n) * q.coeff k * (unitScale t q).coeff n := by
  simp only [unitScale,coeff_C_mul,coeff_dilate]
  conv_lhs => rw [← Nat.sub_add_cancel hk,pow_add]
  rw [Nat.sub_add_cancel hk]
  ring

theorem unitScale_degree {f : ℕ → RPoly} {q : RPoly} {m : ℕ} (hr : Tendsto ρ atTop (𝓝 0))
    (hf : PolyLimit m f q) (hq : q.coeff n ≠ 0)
    (hd : PolyLimit m (fun i => unitScale (ρ i) (f i)) D) : D.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hl := (hd.coeffs k).mul (hf.coeffs n)
  have hu := ((hr.pow (k-n)).mul (hf.coeffs k)).mul (hd.coeffs n)
  have he := tendsto_nhds_unique_of_eventuallyEq hl hu
    (Eventually.of_forall fun i => unitScale_cross _ _ hk.le)
  rw [zero_pow (by omega : k-n ≠ 0),zero_mul,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hq

theorem unitScale_linear (t : ℝ) (q : RPoly) (w : Fin n → ℝ)
    (hw : q.coeff n = ∑ j, w j * q.coeff j.val) :
    (unitScale t q).coeff n =
      ∑ j, w j * t^(n-j.val) * (unitScale t q).coeff j.val := by
  simp only [unitScale,coeff_C_mul,coeff_dilate,hw,mul_sum]
  apply sum_congr rfl
  intro j _
  have hh : t^(n-j.val) * t^j.val = t^n := by rw [← pow_add,Nat.sub_add_cancel j.isLt.le]
  linear_combination -w j * (coeffNorm (dilate t q))⁻¹ * q.coeff j.val * hh

theorem ScaleData.missing (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (he : Even e.ℓ) :
    D.coeff (e.gap-1) = 0 := by
  obtain ⟨w,hw⟩ := missing_weights ha hg he
  have ht := tendsto_finsetSum (univ : Finset (Fin (e.gap-1))) fun j _ =>
    ((h.to_zero.pow (e.gap-1-j.val)).const_mul (w j)).mul (s.dLimit.coeffs j.val)
  have hh (j : Fin (e.gap-1)) : (0:ℝ)^(e.gap-1-j.val) = 0 := zero_pow (by omega)
  simp only [hh,mul_zero,zero_mul,sum_const_zero] at ht
  exact tendsto_nhds_unique_of_eventuallyEq (s.dLimit.coeffs _) ht
    (h.core.mono fun i hi => unitScale_linear _ _ w (hw _ hi))

theorem unitScale_roots {q : RPoly} {t : ℝ} (hq : q ≠ 0) (ht : 0 < t) :
    (((unitScale t q).map Complex.ofRealHom).roots.map (fun z => (t:ℂ)*z)) =
      (q.map Complex.ofRealHom).roots := by
  have hc : Complex.ofRealHom (coeffNorm (dilate t q))⁻¹ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale_positive hq ht.ne').ne')
  rw [unitScale,Polynomial.map_mul,Polynomial.map_C,roots_C_mul _ hc,dilate,
    Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Complex.ofRealHom_eq_coe]
  simpa only [map_zero,add_zero] using
    map_roots_comp_C_mul_X_add_C (q.map Complex.ofRealHom) (t:ℂ) 0
      (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne'))

theorem unitScale_disc {q : RPoly} {t R B δ : ℝ} (hq : q ≠ 0) (ht : 0 < t) (hb : B < R)
    (hr : ∀ z : ℂ, (q.map Complex.ofRealHom).eval z = 0 → ‖z‖ < δ → ‖z‖ ≤ B*t) :
    discCount δ (q.map Complex.ofRealHom) ≤ discCount R ((unitScale t q).map Complex.ofRealHom) := by
  unfold discCount
  rw [← unitScale_roots hq ht,Multiset.filter_map,Multiset.card_map]
  apply Multiset.card_le_card
  refine Multiset.le_filter.mpr ⟨Multiset.filter_le _ _,?_⟩
  intro z hz
  obtain ⟨hz,hz'⟩ := Multiset.mem_filter.mp hz
  have hm : (t:ℂ)*z ∈ (q.map Complex.ofRealHom).roots := by
    rw [← unitScale_roots hq ht]
    exact Multiset.mem_map.mpr ⟨_,hz,rfl⟩
  have h := hr _ (isRoot_of_mem_roots hm) hz'
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,mul_comm] at h
  exact (le_of_mul_le_mul_right h ht).trans_lt hb

theorem ScaleData.degreeD (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M)
    (hr : Rule a M y χ) (hl : l.ok a e) (hrig : l.rigid a e) :
    D.natDegree = e.gap := by
  refine (unitScale_degree h.to_zero (h.barD ha) (hl.D_coeff ha hg hrig) s.dLimit).antisymm ?_
  obtain ⟨_,_,δ,B,_,_,hd⟩ := smallRoots a e M y χ ρ v l ha hg hm hr h hl hrig
  obtain ⟨R,hR,hc⟩ := (CLimit.of_real s.dLimit).large
    (Polynomial.map_ne_zero (of_norm_one s.normD)) B
  obtain ⟨i,hi,he,ht⟩ := (h.2.1.and (hd.and hc)).exists
  have hu := unitScale_disc (hi.2.1.1.barD_ne ha hg) hi.1 hR he.2
  rw [show discCount δ _ = e.gap from he.1,ht] at hu
  exact hu.trans ((discCount_le _ _).trans natDegree_map_le)

end CriticalFeedback.Reflection
