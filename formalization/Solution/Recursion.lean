module

public import Solution.SpecialSection
public import Mathlib.Data.Set.Card.Arithmetic

/-! Appendix A. Recursion for the number of distinct complex planes. -/

public section
noncomputable section
open Matrix
open scoped Classical Function

namespace CriticalFeedback.Degree

variable {m N k : ℕ} {I J : Pivot m N} {H : Forms ℂ m N k}

theorem special_sections (I : Pivot m N) (H : Forms ℂ m N k) :
    schubertSections I (special I H) = ⋃ J : Preds I, schubertSections J.val H := by
  ext W
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨Y,hy,he,hs⟩
    obtain ⟨hp,h0⟩ := (special_iff I H Y).mp hs
    obtain ⟨J,hj,hY⟩ := (schubert_boundary hy).mp hp
    exact ⟨⟨J,hj⟩,Y,hY,he,h0⟩
  · rintro ⟨J,Y,hy,he,h0⟩
    have hi := hy.mono J.property.1
    exact ⟨Y,hi,he,(special_iff _ _ _).mpr
      ⟨(schubert_boundary hi).mpr ⟨_,J.property,hy⟩,h0⟩⟩

theorem simple_disjoint {J K : Pivot m N} (hj : simpleSection J H) (hk : simpleSection K H)
    (hne : J ≠ K) : Disjoint (schubertSections J H) (schubertSections K H) := by
  apply Set.disjoint_left.mpr
  intro W hw hv
  obtain ⟨x,hx,-,-⟩ := hj W hw
  obtain ⟨y,hy,-,-⟩ := hk W hv
  obtain ⟨D,hd,he⟩ := (change_basis (chart_frame K K y)).mp (hx.trans hy.symm)
  have h : Pivots (chart K K y) J := he.symm ▸ (chart_pivots J x).mul hd
  exact hne (pivots_unique h (chart_pivots K y))

theorem regular_special (hw : weight I = k+1) (hs : ∀ J : Preds I, simpleSection J.val H) :
    RegularSections I (special I H) := by
  intro W hw'
  rw [special_sections, Set.mem_iUnion] at hw'
  obtain ⟨J,hj⟩ := hw'
  obtain ⟨x,hx,h0,hd⟩ := hs J W hj
  refine ⟨J.val,J.property.adjacent,extendChart I J.val x,?_,?_,
    special_transverse J.property hw hd⟩
  · rw [chart_extend J.property,hx]
  · rw [chartEq,chart_extend J.property,special_iff]
    have hi := (chart_pivots J.val x).inSchubert
    exact ⟨(schubert_boundary (hi.mono J.property.1)).mpr ⟨_,J.property,hi⟩,h0⟩

theorem special_count (hw : weight I = k+1)
    (hs : ∀ J : Preds I, (schubertSections J.val H).Finite ∧
      (schubertSections J.val H).ncard = chains J.val ∧ simpleSection J.val H) :
    (schubertSections I (special I H)).ncard = chains I := by
  have hd : Pairwise (Disjoint on (fun J : Preds I => schubertSections J.val H)) :=
    fun J K h => simple_disjoint (hs J).2.2 (hs K).2.2 (fun he => h (Subtype.ext he))
  rw [special_sections, Set.ncard_iUnion_of_finite (fun J => (hs J).1) hd,
    finsum_eq_sum_of_fintype, chains_step (by omega : 0 < weight I), sum_preds]
  exact Finset.sum_congr rfl fun J _ => (hs J).2.1

theorem zero_count (hw : weight I = 0) {H : Forms ℂ m N 0} (hs : simpleSection I H) :
    (schubertSections I H).Finite ∧ (schubertSections I H).ncard = chains I := by
  let W : Planes ℂ m N := ⟨_,chart_frame I I 0⟩
  have : IsEmpty (Free I I) :=
    Fintype.card_eq_zero_iff.mp ((card_free (adjacent_self I)).trans hw)
  have he : schubertSections I H = {W} := by
    apply Set.Subset.antisymm
    · intro V hv
      obtain ⟨x,hx,-,-⟩ := hs V hv
      rw [Subsingleton.elim x 0] at hx
      exact Set.mem_singleton_iff.mpr (Subtype.ext hx.symm)
    · exact Set.singleton_subset_iff.mpr ⟨_,(chart_pivots I 0).inSchubert,rfl,Subsingleton.elim _ _⟩
  rw [he,chains_zero hw]
  exact ⟨Set.finite_singleton _,Set.ncard_singleton _⟩

theorem general_chains (I : Pivot m N) (hw : weight I = k) :
    General (fun H : Forms ℂ m N k =>
      (schubertSections I H).Finite ∧ (schubertSections I H).ncard = chains I ∧
      simpleSection I H) := by
  induction k generalizing I with
  | zero =>
    apply (general_simple I hw).mono
    intro H hs
    exact ⟨(zero_count hw hs).1,(zero_count hw hs).2,hs⟩
  | succ k ih =>
    have h := general_all (fun J : Preds I => ih J.val (by have := J.property.2; omega))
    obtain ⟨H,hs⟩ := h.exists_form
    exact general_of_regular hw (regular_special hw (fun J => (hs J).2.2)) (special_count hw hs)

theorem schubertRecursion : SchubertRecursion := by
  intro m N _ _ I
  exact ⟨chains_zero,chains_step,chains_factorial I,general_chains I rfl⟩

theorem general_nonzero (I : Pivot m N) (k : ℕ) :
    General (fun H : Forms ℂ m N k => ∀ i, H i ≠ 0) := by
  apply general_all
  intro i
  refine ⟨MvPolynomial.X (i,I),MvPolynomial.X_ne_zero _,fun H hh he => hh ?_⟩
  rw [MvPolynomial.eval_X]
  exact congrFun he I

theorem sections_top {m p k : ℕ} (H : Forms ℂ m (m+p) k) :
    schubertSections (topPivot m p) H = sections H := by
  ext W
  exact ⟨fun ⟨Y,hy,he,h0⟩ => ⟨Y,hy.1,he,h0⟩,
    fun ⟨Y,hy,he,h0⟩ => ⟨Y,⟨hy,fun J _ => below_top J⟩,he,h0⟩⟩

theorem intersectionNumber : IntersectionNumber := by
  intro m p _ _
  have h := general_chains _ (weight_top m p)
  apply ((general_nonzero (topPivot m p) (m*p)).and h).mono
  rintro H ⟨hn,hf,hc,-⟩
  rw [sections_top] at hf hc
  exact ⟨hn,hf,hc.trans (chains_top m p)⟩

end CriticalFeedback.Degree
