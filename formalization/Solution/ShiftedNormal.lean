module

public import Solution.ReflectionParity

/-! # Shifted semicircle orthogonality before and after passage to the limit -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {f g U : Row} {lam κ : ℝ}

@[expose] def shiftedMap : RPoly →ₗ[ℝ] ℝ where
  toFun := shiftedMoment
  map_add' p q := by
    rw [shiftedMoment,add_comp]
    exact map_add momentMap _ _
  map_smul' c p := by
    change shiftedMoment (c • p) = c • shiftedMoment p
    rw [shiftedMoment,smul_eq_C_mul,mul_comp,C_comp,← smul_eq_C_mul]
    exact map_smul momentMap _ _

theorem orth_scaled {k : ℕ} {p : RPoly} (hp : shiftedOrthogonal k p) (c : ℝ) :
    shiftedOrthogonal k (C c * p) := by
  intro g hg
  have he : shiftedMap (p*g) = 0 := hp _ hg
  rw [mul_assoc,← smul_eq_C_mul]
  exact (map_smul shiftedMap c (p*g)).trans (by rw [he,smul_zero])

theorem orth_sub {k : ℕ} {p q : RPoly} (hp : shiftedOrthogonal k p) (hq : shiftedOrthogonal k q) :
    shiftedOrthogonal k (p-q) := by
  intro g hg
  rw [sub_mul]
  exact (map_sub shiftedMap _ _).trans (sub_eq_zero.mpr ((hp g hg).trans (hq g hg).symm))

theorem orth_limit {k b : ℕ} {p : ℕ → RPoly} {P : RPoly} (h : PolyLimit b p P)
    (ho : ∀ᶠ i in atTop, shiftedOrthogonal k (p i)) : shiftedOrthogonal k P := by
  intro g hg
  exact tendsto_nhds_unique ((h.prod (Converges.constant g)).linear shiftedMap)
    (tendsto_const_nhds.congr' (ho.mono fun i hi => (hi g hg).symm))

@[expose] def translated (j : ℕ) : RPoly := (S j).comp (X+3)

theorem hat_sq (i : ℕ) : hat i = sqSub (translated i) := by
  simp [sqSub,translated,hat,comp_assoc,add_comp]

theorem orth_translated {j : ℕ} (ha : 1 ≤ a) (hj : L a - 1 ≤ j)
    {p : RPoly} (hp : p.natDegree ≤ a-1) :
    shiftedOrthogonal (2*a-2) (translated j * p) := by
  intro g hg
  have hd : ((p*g).comp (X-3)).natDegree < j := by
    rw [← C_ofNat 3,translate_degree]
    refine natDegree_mul_le.trans_lt ?_
    unfold L at hj
    omega
  rw [shiftedMoment,mul_assoc,mul_comp,translated,comp_assoc,add_comp,X_comp]
  simp [ofNat_comp]
  rw [← mul_comp,moment_top hd.le,coeff_eq_zero_of_natDegree_lt hd]

theorem rhs_orth (ha : 1 ≤ a) (hf : rowBound (d a) f) (hg : rowBound (d a) g)
    (lam : ℝ) (j : Fin 3) :
    shiftedOrthogonal (2*a-2) (oddPart (normalRhs a lam f g j)) := by
  have hd {Y : Row} (hy : rowBound (d a) Y) :
      (oddPart (dilate lam (Y j))).natDegree ≤ a-1 := by
    have ht : (dilate lam (Y j)).natDegree ≤ d a :=
      grade_nat.mp ((grade_nat.mpr (hy j)).dilHom lam)
    exact (oddPart_degree _).trans (by unfold d at ht; omega)
  simp only [normalRhs,Q,E,hat_sq,oddPart_sub,oddPart_mul,evenPart_sqSub,oddPart_sqSub,
    zero_mul,add_zero]
  exact orth_sub (orth_translated ha le_rfl (hd hf))
    (orth_translated ha (Nat.sub_le _ _) (hd hg))

@[expose] def rescaledNormal (lam : ℝ) (U : Row) (j : Fin 3) : RPoly :=
  C (δ lam)⁻¹ * oddPart (cross U (moveRow lam U) j /ₘ X)

theorem sample_orth (ha : 1 ≤ a) (hp : PairFrame a f g)
    (hn : NormalEquation a lam f g U κ) (j : Fin 3) :
    shiftedOrthogonal (2*a-2) (rescaledNormal lam U j) := by
  rw [rescaledNormal,hn.2.2,mul_assoc,mul_divByMonic_cancel_left _ monic_X,oddPart_C_mul]
  exact orth_scaled (orth_scaled (rhs_orth ha hp.1 hp.2.1 _ _) _) _

theorem rescaled_limit {l : ℕ → ℝ} {u : ℕ → Row} {b : ℕ}
    (hl : Tendsto l atTop (𝓝[≠] (-1))) (hu : polyRowLimit b u U) (j : Fin 3) :
    PolyLimit b (fun i => rescaledNormal (l i) (u i) j)
      (normalMoment (evenPart ∘ U) (oddPart ∘ U) j) := by
  have ht := tendsto_nhdsWithin_iff.mp hl
  have hv : ∀ᶠ i in atTop, validQ (l i) :=
    ((ht.1.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))).and ht.2).mono fun _ h => h
  let b' i := if l i < 0 ∧ l i ≠ -1 then l i else -2
  have hb : ∀ i, validQ (b' i) := by
    intro i; unfold b';split
    · assumption
    exact ⟨by norm_num,by norm_num⟩
  have he : l =ᶠ[atTop] b' := hv.mono fun _ h => (ite_eq_left h).symm
  have h : PolyLimit b (fun i => rescaledNormal (b' i) (u i) j)
      (normalMoment (evenPart ∘ U) (oddPart ∘ U) j) := by
    have hlim (k r : Fin 3) := odd_bracket_limit hb (ht.1.congr' he) (hu k) (hu r)
    fin_cases j
    · exact hlim 1 2
    · exact hlim 2 0
    · exact hlim 0 1
  have heq : (fun i => rescaledNormal (b' i) (u i) j) =ᶠ[atTop]
      fun i => rescaledNormal (l i) (u i) j :=
    he.mono fun i hi => congrArg (fun t => rescaledNormal t (u i) j) hi.symm
  exact ⟨h.1,(h.2.1.and heq).mono fun i hi => hi.2 ▸ hi.1,
    fun k => (h.coeffs k).congr' (heq.mono fun i hi => congrArg (·.coeff k) hi)⟩

end CriticalFeedback.Reflection
