module

public import Solution.CoefficientLimits

/-! # Unit tuples and the divided limit at zero perturbation -/

public section
noncomputable section
open Polynomial Filter Topology

namespace CriticalFeedback.Two
variable {ι : Type} {l : Filter ι} {u v : ι → RPoly} {f g : RPoly}
  {d k ℓ : ℕ} {M : RPoly → RPoly}

theorem Operator.limit (hm : Operator d M) (hu : Converges l d u f) :
    CoeffTendsto l (fun i => M (u i)) (M f) := by
  intro j
  rw [hm.expand hu.1,finsetSum_coeff]
  simp only [coeff_C_mul]
  have ht := tendsto_finsetSum (Finset.range (d+1))
    (fun r _ => (hu.2.2 r).mul_const ((M (X^r)).coeff j))
  refine ht.congr' ?_
  filter_upwards [hu.2.1] with i hi
  rw [hm.expand hi,finsetSum_coeff]
  simp only [coeff_C_mul]

theorem limit_perturb (hm : Operator (d/2) M) (hu : Converges l d u f)
    {ε : ι → ℝ} {a : ℝ} (ha : Tendsto ε l (𝓝 a)) :
    CoeffTendsto l (fun i => perturb (ε i) M (u i)) (perturb a M f) := by
  have he : Converges l (d/2) (fun i => evenPart (u i)) (evenPart f) :=
    ⟨(evenPart_degree _).trans (Nat.div_le_div_right hu.1),
      hu.2.1.mono (fun _ hi => (evenPart_degree _).trans (Nat.div_le_div_right hi)),
      hu.coeffs.even⟩
  have ho : Converges l (d/2) (fun i => oddPart (u i)) (oddPart f) :=
    ⟨(oddPart_degree _).trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hu.1)),
      hu.2.1.mono (fun _ hi => (oddPart_degree _).trans
        (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hi))), hu.coeffs.odd⟩
  exact hu.coeffs.odd.square.add
    ((((CoeffTendsto.const l X).mul (hm.limit he).square).add (hm.limit ho).square).C_mul ha)

theorem product_limit (hk : k ≤ d) (hu : Converges l (d-k) u f) (hv : Converges l k v g) :
    Converges l d (fun i => u i * v i) (f*g) := by
  have hx : d-k+k = d := Nat.sub_add_cancel hk
  exact ⟨natDegree_mul_le.trans ((Nat.add_le_add hu.1 hv.1).trans hx.le),
    (hu.2.1.and hv.2.1).mono fun _ h =>
      natDegree_mul_le.trans ((Nat.add_le_add h.1 h.2).trans hx.le),
    hu.coeffs.mul hv.coeffs⟩

theorem limit_alternating (hk : k ≤ d) (hm : Operator (d/2) M)
    {b : ι → Fin ℓ → RPoly} {h : Fin ℓ → RPoly}
    (hb : ∀ j, Converges l (d-k) (fun i => b i j) (h j))
    (hu : Converges l k u f) (hv : Converges l k v g)
    {ε : ι → ℝ} {a : ℝ} (ha : Tendsto ε l (𝓝 a)) :
    CoeffTendsto l (fun i => alternating (perturb (ε i) M) (b i) (u i) (v i))
      (alternating (perturb a M) h f g) := by
  apply CoeffTendsto.sum
  intro j _
  have hf := product_limit hk (hb j) hu
  have hg := product_limit hk (hb j) hv
  exact (hf.coeffs.mul (limit_perturb hm hg ha)).sub (hg.coeffs.mul (limit_perturb hm hf ha))

theorem compact_unit {b : ℕ → Fin ℓ → RPoly} {F G : ℕ → RPoly}
    (ha : ∀ n, UnitData d k (b n) (F n) (G n)) :
    ∃ (φ : ℕ → ℕ) (h : Fin ℓ → RPoly) (f g : RPoly), StrictMono φ ∧
      UnitData d k h f g ∧ PolyLimit k (F ∘ φ) f ∧ PolyLimit k (G ∘ φ) g ∧
      ∀ i, PolyLimit (d-k) (fun n => b (φ n) i) (h i) := by
  let deg : Fin ℓ ⊕ Bool → ℕ := Sum.elim (fun _ => d-k) (fun _ => k)
  let p (n : ℕ) : Fin ℓ ⊕ Bool → RPoly := Sum.elim (b n) (fun t => if t then G n else F n)
  have hd (n) (j) : (p n j).natDegree ≤ deg j := by
    rcases j with i | (_|_)
    · exact (ha n).1.2.2.2.2.2.2 i
    · exact (ha n).1.2.2.1
    · exact (ha n).1.2.2.2.1
  have hu (n) (j) : coeffDot (deg j) (p n j) (p n j) ≤ 1 := by
    rcases j with i | (_|_)
    · exact (Finset.single_le_sum (f := fun r => coeffDot (d-k) (b n r) (b n r))
        (fun _ _ => coeffDot_nonneg _ _) (Finset.mem_univ i)).trans (ha n).2.2.2.2.le
    · exact (ha n).2.1.le
    · exact (ha n).2.2.1.le
  obtain ⟨φ,y,hφ,hy⟩ := compact_coefficients deg p hd hu
  let f := y (.inr false)
  let g := y (.inr true)
  let h (i) := y (.inl i)
  have hf : PolyLimit k (F ∘ φ) f := hy (.inr false)
  have hg : PolyLimit k (G ∘ φ) g := hy (.inr true)
  have hh (i) : PolyLimit (d-k) (fun n => b (φ n) i) (h i) := hy (.inl i)
  refine ⟨φ,h,f,g,hφ,?_,hf,hg,hh⟩
  have ef := (show Converges atTop k (F ∘ φ) f from hf).coeffs
  have eg := (show Converges atTop k (G ∘ φ) g from hg).coeffs
  have eh (i) : CoeffTendsto atTop (fun n => b (φ n) i) (h i) := (hh i).2.2
  have ha₁ : coeffDot k f f = 1 := tendsto_nhds_unique (ef.dot ef k)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (ha _).2.1.symm))
  have ha₂ : coeffDot k g g = 1 := tendsto_nhds_unique (eg.dot eg k)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (ha _).2.2.1.symm))
  have ha₃ : coeffDot k f g = 0 := tendsto_nhds_unique (ef.dot eg k)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (ha _).2.2.2.1.symm))
  have ha₄ : (∑ i, coeffDot (d-k) (h i) (h i)) = 1 := tendsto_nhds_unique
    (tendsto_finsetSum _ (fun i _ => (eh i).dot (eh i) (d-k)))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (ha _).2.2.2.2.symm))
  exact ⟨⟨(ha 0).1.1,(ha 0).1.2.1,hf.1,hg.1,independent_of_dot ha₁ ha₂ ha₃,
    tuple_ne_of_dot ha₄,fun i => (hh i).1⟩,ha₁,ha₂,ha₃,ha₄⟩

theorem dividedLimit : DividedLimit := by
  intro d k ℓ T M hd ht _ hm ε b F G hε he
  obtain ⟨φ,h,f,g,hφ,ha,hf,hg,hh⟩ := compact_unit fun n => (he n).1
  refine ⟨φ,h,f,g,hφ,ha,hf,hg,hh,?_,?_⟩
  · have hl := (hε.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
    have hh' := limit_alternating (b := b ∘ φ) ha.1.2.1 hm.operator hh hf hg hl
    have hn : T ≠ 0 := ne_zero_of_natDegree_gt (show 0 < T.natDegree by
      rw [ht.1];have := hd.1;omega)
    obtain ⟨c,hc⟩ := hh'.line hn (Eventually.of_forall fun n => (he (φ n)).2)
    have ho := congrArg oddPart hc
    rw [(evenFactorization ℓ h f g M).2.1,evenFactor_eq,← sqSub_mul,oddPart_sqSub,
      oddPart_C_mul] at ho
    have hz := C_eq_zero.mp ((mul_eq_zero.mp ho.symm).resolve_right (ht.odd_ne hd.1))
    rw [hc,hz,C_0,zero_mul]
  · have hl := limit_alternating (b := b ∘ φ) ha.1.2.1 hm.operator hh hf hg
      (tendsto_const_nhds (x := (1 : ℝ)))
    apply hl.odd.line (ht.odd_ne hd.1)
    have hpos : ∀ᶠ n in atTop, 0 < ε (φ n) :=
      (hε.comp hφ.tendsto_atTop).eventually self_mem_nhdsWithin
    filter_upwards [hpos] with n hn
    obtain ⟨c,hc⟩ := (he (φ n)).2
    have ho := congrArg oddPart hc
    rw [(evenFactorization _ _ _ _ _).2.2, oddPart_C_mul] at ho
    refine ⟨c / ε (φ n),?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hn.ne')
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hn.ne']
    exact ho

end CriticalFeedback.Two
