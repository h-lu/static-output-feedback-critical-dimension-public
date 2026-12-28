module

public import Solution.NormalBasis

/-! # Uniform exclusion in a two-sided punctured neighborhood of reflection -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {a : ℕ} {U D I J f g : Row} {lam : ℝ}

theorem perpendicular_coeff (h : ∀ i, dot U (constV (vCoeff D i)) = 0) (j : ℕ) :
    dot D (constV (vCoeff U j)) = 0 := by
  ext i
  have he := congrArg (fun p : RPoly => p.coeff j) (h i)
  simpa only [dot,constV,vCoeff,finsetSum_coeff,Function.comp_apply,coeff_mul_C,coeff_zero,
    mul_comm] using he

theorem perpendicular_parts (h : ∀ R ∈ ({evenPart ∘ f,oddPart ∘ f,
    evenPart ∘ g,oddPart ∘ g} : Set Row), ∀ i, dot U (constV (vCoeff R i)) = 0)
    (hp : PairFrame a f g) : U = 0 := by
  have ht (j : ℕ) : vCoeff U j = 0 := by
    apply hp.2.2
    · have he := perpendicular_coeff (h (evenPart ∘ f) (by simp)) j
      have ho := perpendicular_coeff (h (oddPart ∘ f) (by simp)) j
      change applyV f (constV (vCoeff U j)) = 0
      rw [parts_applyV,show applyV (part 0 f) _ = 0 from he,
        show applyV (part 1 f) _ = 0 from ho]
      simp
    · have he := perpendicular_coeff (h (evenPart ∘ g) (by simp)) j
      have ho := perpendicular_coeff (h (oddPart ∘ g) (by simp)) j
      change applyV g (constV (vCoeff U j)) = 0
      rw [parts_applyV,show applyV (part 0 g) _ = 0 from he,
        show applyV (part 1 g) _ = 0 from ho]
      simp
  funext k
  ext j
  simpa only [Pi.zero_apply,coeff_zero] using (show (U k).coeff j = 0 from congrFun (ht j) k)

theorem limit_vanish (ha : 1 ≤ a) (hp : PairFrame a f g)
    (h : ∀ D ∈ ({evenPart ∘ f,oddPart ∘ f,evenPart ∘ g,oddPart ∘ g} : Set Row),
      dot I D = 0 ∧ dot J D = 0)
    (ho : ∀ k, shiftedOrthogonal (2*a-2) (normalMoment I J k)) : I = 0 ∧ J = 0 := by
  have he {Y : Row} (hy : rowBound (d a) Y) : rowBound a (evenPart ∘ Y) := fun j =>
    (evenPart_degree _).trans (by have := hy j;unfold d at this;omega)
  have ht {Y : Row} (hy : rowBound (d a) Y) : rowBound a (oddPart ∘ Y) := fun j =>
    (oddPart_degree _).trans (by have := hy j;unfold d at this;omega)
  have hd : ∀ D ∈ ({evenPart ∘ f,oddPart ∘ f,evenPart ∘ g,oddPart ∘ g} : Set Row),
      rowBound a D := by
    rintro D (rfl|rfl|rfl|hD)
    · exact he hp.1
    · exact ht hp.1
    · exact he hp.2.1
    rw [Set.mem_singleton_iff.mp hD];exact ht hp.2.1
  have hw := fun D hD => (normalMomentTest a I J D ha (hd D hD) (h D hD).1 (h D hD).2 ho).2
  exact ⟨perpendicular_parts (fun D hD i => (hw D hD i).1) hp,
    perpendicular_parts (fun D hD i => (hw D hD i).2) hp⟩

theorem normalized_bad (ha : 1 ≤ a) (hn : ¬ noNormal a lam) :
    ∃ (Y : Three a) (U : Row) (κ : ℝ), Y ∈ stiefel 3 (N a) ∧ rowBound (2*d a) U ∧
      rowNorm U = 1 ∧ NormalEquation a lam (F a Y) (G a Y) U κ := by
  unfold noNormal at hn
  push Not at hn
  obtain ⟨f,g,hp,U,hU,hne,κ,h⟩ := hn
  obtain ⟨Y,⟨rfl,rfl⟩,_⟩ := (pairCoordinates a ha).2.2.2.2 f g hp.1 hp.2.1
  obtain ⟨T,ht,hy⟩ := normalize_real ((frame_iff_pair ha Y).mpr hp)
  let R := (Tᵀ)⁻¹
  have hi : IsUnit Tᵀ.det := isUnit_iff_ne_zero.mpr (by rw [det_transpose];exact ht)
  have hr : R*Tᵀ = 1 := nonsing_inv_mul _ hi
  let V := rightRow R U
  have hv : V ≠ 0 := by
    intro he
    apply hne
    rw [← right_twice hr U,show rightRow R U = 0 from he,rightRow,zero_vecMul]
  have hn' := normV_eq_zero.not.mpr hv
  let c := (normV V)⁻¹
  refine ⟨Y*T,scaleV (C c) V,c^2 * (R.det*κ),hy,gradeV_nat.mp
    (((gradeV_nat.mpr hU).rightRow R).scale _),?_,?_⟩
  · change normV (scaleV (C c) V) = 1
    rw [normV_scale,abs_of_nonneg (inv_nonneg.mpr (normV_nonneg V)),inv_mul_cancel₀ hn']
  rw [F_right ha,G_right ha]
  exact normal_scale (normal_right h hr (mul_nonsing_inv _ hi)) _

theorem normalExclusion : NormalExclusion := by
  intro a ha
  have he : ∀ᶠ lam in 𝓝[≠] (-1 : ℝ), noNormal a lam := by
    by_contra hn
    obtain ⟨lam,hl,hh⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
    choose Y U κ h using fun i => normalized_bad ha (hh i)
    have : FirstCountableTopology (Three a) :=
      inferInstanceAs (FirstCountableTopology (Fin (N a) → Fin 3 → ℝ))
    obtain ⟨Z,hz,φ,hφ,ht⟩ := compact_stiefel.tendsto_subseq (x := Y) (fun i => (h i).1)
    obtain ⟨ψ,V,hψ,hv⟩ := normV_compact zero_lt_one (u := U ∘ φ)
      (fun i => gradeV_nat.mpr (h (φ i)).2.1) (fun i => (h (φ i)).2.2.1.le)
    obtain ⟨_,hp,ho⟩ := normalLimit a (lam ∘ φ ∘ ψ) (κ ∘ φ ∘ ψ) (Y ∘ φ ∘ ψ)
      (U ∘ φ ∘ ψ) Z V ha (hl.comp (hφ.comp hψ).tendsto_atTop)
      (fun i => h (φ (ψ i))) (ht.comp hψ.tendsto_atTop) hv
    obtain ⟨hi,hj⟩ := limit_vanish ha ((frame_iff_pair ha Z).mp (stiefel_frame hz)) hp ho
    have he : V = 0 := by
      funext j
      rw [parts_eq (V j),show evenPart (V j) = 0 from congrFun hi j,
        show oddPart (V j) = 0 from congrFun hj j]
      simp
    have hn' := hv.unit (fun i => (h (φ (ψ i))).2.2.1)
    rw [he,normV_zero] at hn'
    exact zero_ne_one hn'
  exact (show ∀ᶠ lam in 𝓝[≠] (-1:ℝ), lam < 0 from nhdsWithin_le_nhds
    (gt_mem_nhds (by norm_num))).and (eventually_mem_nhdsWithin.and he)

end CriticalFeedback.Reflection
