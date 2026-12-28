module

public import Solution.GraphMinors

/-! # Determinants with pure leading rows and triangular trailing columns -/

public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation
variable {R : Type} [CommRing R] {n i r k : ℕ}

@[expose] def window (h : i+r ≤ n) (x : Fin r) : Fin n := ⟨i+x.val,by omega⟩

theorem det_window (A : Mat R n n) (t : R) (h : i+r+k = n)
    (h₁ : ∀ x : Fin n, x.val < i → ∀ y, A x y = (1 : Mat R n n) x y)
    (h₂ : ∀ x y : Fin n, i+r ≤ y.val → x < y → A x y = 0)
    (h₃ : ∀ x : Fin n, i+r ≤ x.val → A x x = t) :
    A.det = (A.submatrix (window (show i+r ≤ n by omega)) (window (show i+r ≤ n by omega))).det *
      t^k := by
  let f := window (show i+(r+k) ≤ n by omega)
  have hf : Function.Injective f := by
    intro x y he
    have := congrArg Fin.val he
    simp only [f,window] at this
    omega
  have ha : A.det = (A.submatrix f f).det := det_changed A hf (by
    intro x hx
    apply h₁
    by_contra! hle
    exact hx ⟨⟨x.val-i,by omega⟩,Fin.ext (Nat.add_sub_of_le hle)⟩)
  let B := (A.submatrix f f).submatrix finSumFinEquiv finSumFinEquiv
  have hl (x : Fin r) : (f (finSumFinEquiv (.inl x))).val = i+x.val := rfl
  have hr (x : Fin k) : (f (finSumFinEquiv (.inr x))).val = i+(r+x.val) := rfl
  have hz : B.toBlocks₁₂ = 0 := by
    apply Matrix.ext
    intro x y
    apply h₂
    · rw [hr];omega
    rw [Fin.lt_def,hl,hr]
    omega
  have ht : B.toBlocks₂₂.IsLowerTriangular := by
    intro x y hxy
    change x < y at hxy
    apply h₂
    · rw [hr];omega
    rw [Fin.lt_def,hr,hr]
    omega
  have hd : B.toBlocks₂₂.det = t ^ k := by
    rw [det_of_isLowerTriangular _ ht]
    refine (prod_congr rfl (g := fun _ => t) ?_).trans (by simp)
    intro x _
    apply h₃
    rw [hr];omega
  rw [ha,← det_submatrix_equiv_self finSumFinEquiv]
  change B.det = _
  conv_lhs => rw [← fromBlocks_toBlocks B,hz,det_fromBlocks_zero₁₂,hd]
  rfl

end CriticalFeedback.Dilation
