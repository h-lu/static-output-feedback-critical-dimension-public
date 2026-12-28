module

public import Solution.LocalBranch

/-! Compactness prevents unaccounted-for roots entering from other charts. -/

public section
noncomputable section
open Filter Topology Matrix
open scoped Classical

namespace CriticalFeedback

theorem finite_local_cover {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hc : IsCompact S) {x : X} (P : X → Y → Prop) (Q : X → Y → B → Prop)
    (h : ∀ y ∈ S, ∃ T : Set B, T.Finite ∧
      ∀ᶠ u : X × Y in 𝓝 (x,y), P u.1 u.2 → ∃ b ∈ T, Q u.1 u.2 b) :
    ∃ T : Set B, T.Finite ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ S, P z y → ∃ b ∈ T, Q z y b := by
  refine hc.induction_on (p := fun s => ∃ T : Set B, T.Finite ∧
    ∀ᶠ z in 𝓝 x, ∀ y ∈ s, P z y → ∃ b ∈ T, Q z y b) ?_ ?_ ?_ ?_
  · exact ⟨∅,Set.finite_empty,Eventually.of_forall fun _ y hy => (Set.notMem_empty y hy).elim⟩
  · rintro s t hs ⟨T,ht,he⟩
    exact ⟨T,ht,he.mono fun _ hz y hy => hz y (hs hy)⟩
  · rintro s t ⟨T,ht,he⟩ ⟨U,hu,hf⟩
    refine ⟨T ∪ U,ht.union hu,?_⟩
    filter_upwards [he,hf] with z hz hw
    rintro y (hy|hy) hp
    · obtain ⟨b,hb,hq⟩ := hz y hy hp
      exact ⟨b,Or.inl hb,hq⟩
    · obtain ⟨b,hb,hq⟩ := hw y hy hp
      exact ⟨b,Or.inr hb,hq⟩
  · intro y hy
    obtain ⟨T,ht,he⟩ := h y hy
    rw [nhds_prod_eq, Filter.eventually_iff, mem_prod_iff] at he
    obtain ⟨U,hu,V,hv,hs⟩ := he
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, T,ht,mem_of_superset hu
      fun z hz y' hy' => hs (show (z,y') ∈ U ×ˢ V from ⟨hz,hy'⟩)⟩

namespace Degree
variable {m N k : ℕ} {I : Pivot m N} {H : Forms ℂ m N k}

/-- Failure of equality of the two spans is open on pairs of frames. -/
theorem eventually_ne_span {X : Type} [TopologicalSpace X] {s : X}
    {A B : X → Mat ℂ N m} (ha : ContinuousAt A s) (hb : ContinuousAt B s)
    (hA : Frame (A s)) (hB : Frame (B s)) (hn : spanCols (A s) ≠ spanCols (B s)) :
    ∀ᶠ t in 𝓝 s, spanCols (A t) ≠ spanCols (B t) := by
  obtain ⟨r,hr⟩ := hA.minor_ne_zero
  let Z := fun t => normalizedBasis (A t) r
  have hz : ContinuousAt Z s := mat_mul_at ha (mat_inv_at
    ((continuous_id.matrix_submatrix r id).continuousAt.comp ha) hr)
  have hc := mat_mul_at hz ((continuous_id.matrix_submatrix r id).continuousAt.comp hb)
  have hne : Z s * ((B s).submatrix r id) - B s ≠ 0 := by
    intro he
    obtain he' := sub_eq_zero.mp he
    apply hn
    rw [← normalizedBasis_span hr]
    exact (change_basis hB).mpr ⟨_,Frame.right (he'.symm ▸ hB),he'.symm⟩
  have hm := (hc.sub hb).eventually_ne hne
  have he := ((continuous_id.matrix_submatrix r id).matrix_det.continuousAt.comp ha).eventually_ne hr
  filter_upwards [hm,he] with t ht hd
  intro hs
  have hsp : spanCols (B t) ≤ spanCols (Z t) :=
    (hs.symm.trans (normalizedBasis_span hd).symm).le
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp hsp
  apply ht
  change Z t * (B t).submatrix r id - B t = 0
  have heq : (Z t).submatrix r id = 1 := normalizedBasis_rows hd
  rw [hD, submatrix_mul _ _ r id id Function.bijective_id, submatrix_id_id, heq,
    Matrix.one_mul, sub_self]

theorem branch_cover (Y : ↥(schubertSections I H) → Forms ℂ m N k → Mat ℂ N m)
    (hY : ∀ w, IsBranch I H w.val (Y w)) :
    ∃ T : Set ↥(schubertSections I H), T.Finite ∧ ∀ᶠ K in 𝓝 H,
      ∀ W ∈ schubertSections I K, ∃ w ∈ T, W.val = spanCols (Y w K) := by
  let P := fun K Z => InSchubert Z I ∧ equations (k := k) K Z = 0
  let Q := fun K (Z : Mat ℂ N m) w => spanCols Z = spanCols (Y w K)
  have hl (Z : Mat ℂ N m) (hz : Z ∈ orthFrames ℂ m N) :
      ∃ T : Set ↥(schubertSections I H), T.Finite ∧
        ∀ᶠ u : Forms ℂ m N k × Mat ℂ N m in 𝓝 (H,Z),
          P u.1 u.2 → ∃ w ∈ T, Q u.1 u.2 w := by
    have hf := orthFrame_frame hz
    by_cases he : equations H Z = 0
    · by_cases hi : InSchubert Z I
      · let w : ↥(schubertSections I H) := ⟨⟨_,hf⟩, Z,hi,rfl,he⟩
        refine ⟨{w},Set.finite_singleton _,?_⟩
        exact ((hY w).2.2.2.2 Z hf rfl).mono fun u hu hp => ⟨w,rfl,hu hp.1 hp.2⟩
      have hh : ¬∀ L, plucker Z L ≠ 0 → Below L I := fun h => hi ⟨hf,h⟩
      push Not at hh
      obtain ⟨L,hL,hb⟩ := hh
      refine ⟨∅,Set.finite_empty,?_⟩
      have he' : ∀ᶠ u : Forms ℂ m N k × Mat ℂ N m in 𝓝 (H,Z), plucker u.2 L ≠ 0 :=
        ((continuous_plucker L).comp continuous_snd).continuousAt.eventually_ne hL
      exact he'.mono fun _ hn hp => (hb (hp.1.2 L hn)).elim
    · refine ⟨∅,Set.finite_empty,?_⟩
      have he' : ∀ᶠ u : Forms ℂ m N k × Mat ℂ N m in 𝓝 (H,Z), equations u.1 u.2 ≠ 0 :=
        continuous_equations.continuousAt.eventually_ne he
      exact he'.mono fun _ hn hp => (hn hp.2).elim
  obtain ⟨T,ht,he⟩ := finite_local_cover compact_orthFrames P Q hl
  refine ⟨T,ht,?_⟩
  filter_upwards [he] with K hK
  rintro W ⟨Z,hz,hw,h0⟩
  obtain ⟨D,hd,hf⟩ := normalize_frame hz.1
  obtain ⟨w,hm,hq⟩ := hK _ hf ⟨hz.mul hd,by rw [equations_mul, h0, smul_zero]⟩
  exact ⟨w,hm,hw.symm.trans ((spanCols_mul _ hd).symm.trans hq)⟩

theorem regular_count (hr : RegularSections I H) :
    (schubertSections I H).Finite ∧
    ∀ᶠ K in 𝓝 H, (schubertSections I K).Finite ∧
      (schubertSections I K).ncard = (schubertSections I H).ncard := by
  choose Y hY using (fun w : ↥(schubertSections I H) => branch_exists hr w.property)
  obtain ⟨T,ht,he⟩ := branch_cover Y hY
  have hf : (schubertSections I H).Finite := by
    apply (ht.image Subtype.val).subset
    intro W hw
    obtain ⟨w,hm,hw⟩ := he.self_of_nhds W hw
    exact ⟨w,hm,Subtype.ext ((hY w).1.symm.trans hw.symm)⟩
  refine ⟨hf,?_⟩
  let A := ↥(schubertSections I H)
  have : Finite A := hf
  let T' := fun K (w : A) => (⟨_,((hY w).2.2.1 K).1⟩ : Planes ℂ m N)
  have hsol : ∀ᶠ K in 𝓝 H, ∀ w : A, T' K w ∈ schubertSections I K :=
    eventually_all.mpr fun w => (hY w).2.2.2.1.mono fun K hk =>
      ⟨Y w K,(hY w).2.2.1 K,rfl,hk⟩
  have hin : ∀ᶠ K in 𝓝 H, ∀ w v : A, T' K w = T' K v → w = v := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun v => ?_
    by_cases h : w = v
    · exact Eventually.of_forall fun _ _ => h
    have hn : spanCols (Y w H) ≠ spanCols (Y v H) :=
      fun e => h (Subtype.ext (Subtype.ext ((hY w).1.symm.trans (e.trans (hY v).1))))
    exact (eventually_ne_span (hY w).2.1 (hY v).2.1 ((hY w).2.2.1 H).1
      ((hY v).2.2.1 H).1 hn).mono fun _ hk e => (hk (congrArg Subtype.val e)).elim
  filter_upwards [he,hsol,hin] with K hK hk hi
  have hset : schubertSections I K = Set.range (T' K) := by
    refine Set.Subset.antisymm (fun W hw => ?_) (Set.range_subset_iff.mpr hk)
    obtain ⟨w,-,he⟩ := hK W hw
    exact ⟨w,Subtype.ext he.symm⟩
  rw [hset]
  exact ⟨Set.finite_range _,Set.ncard_range_of_injective (fun {_ _} => hi _ _)⟩

end Degree
end CriticalFeedback
