module

public import Solution.MiddleTail

/-! # Transversality even when the limiting graph loses its projection -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation

variable {s i : ℕ} {u v : RFVec s} {l : Block} {b : ℕ → RF}

theorem restrict_vec (hi : i ≤ s) (hu : ∀ j : Fin s, j.val < i → u j = 0) (A : Mat RF s s) :
    let f := window (show i+(s-i) ≤ s by omega)
    (A *ᵥ u) ∘ f = A.submatrix f f *ᵥ (u ∘ f) := by
  intro f
  have hf : Function.Injective f := by
    intro x y h
    have hv := congrArg Fin.val h
    simp only [f,window] at hv
    omega
  funext x
  change (∑ j, A (f x) j * u j) = ∑ k, A (f x) (f k) * u (f k)
  rw [← sum_image (f := fun j => A (f x) j * u j) hf.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  have h : j.val < i := by
    by_contra! h
    exact hj (mem_image.mpr ⟨⟨j.val-i,by omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le h)⟩)
  rw [hu j h,mul_zero]

theorem early_zero (he : middleY s l b *ᵥ u = rotate (middleY s l b) *ᵥ v)
    (j : Fin s) (hj : j.val < l.i) : u j = 0 ∧ v j = 0 := by
  obtain ⟨h₁,h₂⟩ := rotated_block he
  have hv := congrFun h₁ j
  have hu := congrFun h₂ j
  simp only [mulVec,dotProduct,Pi.neg_apply,Matrix.map_apply,(middle_early b j hj _).1,
    (middle_early b j hj _).2,map_zero,zero_mul,sum_const_zero,apply_ite flipHom,
    ite_mul,sum_ite_eq,mem_univ,ite_true,eq_neg_iff_add_eq_zero,zero_add] at hu hv
  exact ⟨(mul_eq_zero.mp hu).resolve_left (sg_ne _),(mul_eq_zero.mp hv).resolve_left
    ((map_ne_zero_iff _ flipHom.injective).mpr (sg_ne _))⟩

theorem intersection_zero (hl : l.i+l.r+l.k = s)
    (he : middleY s l b *ᵥ u = rotate (middleY s l b) *ᵥ v) : u = 0 := by
  let f := window (show l.i+(s-l.i) ≤ s by omega)
  obtain ⟨h₁,h₂⟩ := rotated_block he
  have hu := restrict_vec (show l.i ≤ s by omega) (u := u) (fun j hj => (early_zero he j hj).1)
  have hv := restrict_vec (show l.i ≤ s by omega) (u := v) (fun j hj => (early_zero he j hj).2)
  obtain ⟨hx,hy⟩ := middle_tail b hl
  have ht : (upper (middleY s l b) *ᵥ u) ∘ f =
      -(((lower (middleY s l b)).map flipHom *ᵥ v) ∘ f) := by rw [h₁];rfl
  have hb : (lower (middleY s l b) *ᵥ u) ∘ f =
      ((upper (middleY s l b)).map flipHom *ᵥ v) ∘ f := by rw [h₂]
  rw [hu,hv,submatrix_map,hx,hy,one_mulVec] at ht
  rw [hu,hv,submatrix_map,hx,hy,Matrix.map_one _ (map_zero _) (map_one _),one_mulVec] at hb
  have hz : u ∘ f = 0 := (reflected_trivial (tailCoeff l b) (s-l.i) _ _ ⟨hb,by rw [ht,neg_neg]⟩).1
  funext j
  by_cases hj : j.val < l.i
  · exact (early_zero he j hj).1
  let k : Fin (s-l.i) := ⟨j.val-l.i,by omega⟩
  rw [show j = f k from Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)).symm]
  exact congrFun hz k

theorem middle_disjoint (hl : l.i+l.r+l.k = s) (b : ℕ → RF) :
    Disjoint (spanCols (middleY s l b)) (spanCols (rotate (middleY s l b))) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  rw [intersection_zero (l := l) (b := b) hl hv.symm,map_zero]

theorem middleBlock : MiddleBlock := by
  intro s Y hy U h
  obtain ⟨l,b,hl,hb,he⟩ := mixed_middle (adjust_frame hy) h
  refine ⟨⟨l,b,hl,hb,he⟩,?_⟩
  have ht : spanCols Y = spanCols (middleY s l b) := by
    rw [middleY,← unadjust_span he,unadjust_adjust]
  rw [ht,rotate_span ht]
  exact middle_disjoint hl b

end CriticalFeedback.Dilation
