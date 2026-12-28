module

public import Solution.DiscCount

/-! # Roots of the reciprocal determinant near zero -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

theorem recovered.along (h : recovered a e y χ ρ v l) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : recovered a e y χ (ρ ∘ φ) (v ∘ φ) l :=
  ⟨h.1.comp hφ,hφ.eventually h.2.1,h.2.2.1.comp_tendsto hφ,h.2.2.2.1.comp_tendsto hφ,
    h.2.2.2.2.1.along hφ,h.2.2.2.2.2.1.along hφ,h.2.2.2.2.2.2.1.comp hφ,h.2.2.2.2.2.2.2⟩

theorem recovered.core (h : recovered a e y χ ρ v l) :
    ∀ᶠ i in atTop, (v i).core.ok e :=
  h.2.1.mono fun _ hi => hi.2.1.1

theorem recovered.barD (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) :
    PolyLimit (e.M a) (fun i => (v i).core.barD e a (-1)) (l.core.barD e a (-1)) :=
  (h.2.2.2.2.1.D ha h.core (l := fun _ => -1) tendsto_const_nhds).reflect

theorem recovered.barY (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) :
    PolyLimit (e.M a-1) (fun i => (v i).core.barY e a (-1)) (l.core.barY e a (-1)) :=
  (h.2.2.2.2.1.Y ha h.core (l := fun _ => -1) tendsto_const_nhds).reflect

theorem recovered.barW (h : recovered a e y χ ρ v l) :
    PolyLimit e.j (fun i => (v i).core.barW e) (l.core.barW e) :=
  h.2.2.2.2.1.2.2.2.reflect

theorem FiniteData.ok.D_ne (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a) : l.D a ≠ 0 :=
  (hl.1.DY_ne ha hg (by norm_num : (-1:ℝ) ≠ 0)).1

theorem FiniteData.ok.D_gap (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hr : l.rigid a e) : (l.D a).natDegree + e.gap = e.M a := by
  rw [hl.dD ha hg,hr.2.2.1]
  have := (hg.basis_bounds ha).2.2.1
  have := Grades.M_pos e a
  omega

theorem FiniteData.ok.D_coeff (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hr : l.rigid a e) : (l.core.barD e a (-1)).coeff e.gap ≠ 0 := by
  have hd := hl.D_gap ha hg hr
  change (reflect (e.M a) (l.D a)).coeff e.gap ≠ 0
  rw [coeff_reflect,revAt_le (by omega),show e.M a - e.gap = (l.D a).natDegree by omega]
  exact leadingCoeff_ne_zero.mpr (hl.D_ne ha hg)

theorem FiniteData.ok.multiplicity (hl : l.ok a e) (ha : 1 ≤ a) (hg : e.ok a)
    (hr : l.rigid a e) : (l.core.barD e a (-1)).rootMultiplicity 0 = e.gap := by
  change (reflect (e.M a) (l.D a)).rootMultiplicity 0 = e.gap
  rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,← hl.D_gap ha hg hr,
    Dilation.reflect_extra le_rfl,mul_comm,
    natTrailingDegree_mul_X_pow (mt reflect_eq_zero_iff.mp (hl.D_ne ha hg))]
  exact (congrArg (· + e.gap) (natTrailingDegree_reverse (l.D a))).trans (zero_add _)

theorem FiniteData.ok.W_coeff (hl : l.ok a e) (hr : l.rigid a e) :
    (l.core.barW e).coeff 0 ≠ 0 := by
  rw [Core.barW,coeff_reflect,revAt_le (Nat.zero_le _),tsub_zero,← hr.2.2.2.2.1]
  exact leadingCoeff_ne_zero.mpr hl.w_ne

theorem recovered.small_disc (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a)
    (hl : l.ok a e) (hr : l.rigid a e) {B : ℝ} (hb : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ R < B ∧ ∀ᶠ i in atTop,
      discCount R (((v i).core.barD e a (-1)).map Complex.ofRealHom) = e.gap := by
  have hm := hl.multiplicity ha hg hr
  rw [eq_rootMultiplicity_map Complex.ofRealHom.injective,map_zero] at hm
  rw [← hm]
  exact (CLimit.of_real (h.barD ha)).small
    (Polynomial.map_ne_zero (mt reflect_eq_zero_iff.mp (hl.D_ne ha hg))) hb

end CriticalFeedback.Reflection
