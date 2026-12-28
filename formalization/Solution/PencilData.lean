module

public import Solution.PencilBlock

/-! # Simultaneous coordinate freedom in a pencil and its conjugate -/

public section
noncomputable section
open Matrix Module
open scoped ComplexConjugate
namespace CriticalFeedback.Pencil
variable {ι κ σ : Type}

theorem variation_matrix [Fintype ι] [DecidableEq ι] (T : Matrix κ ι ℂ) (D : Diff) :
    variation T.toLin' D = (T.map D).toLin' := by
  apply LinearMap.ext
  intro x
  funext i
  rw [variation_apply]
  simp only [dv,Matrix.toLin'_apply,mulVec,dotProduct,Pi.sub_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Matrix.map_apply,Finset.sum_add_distrib,add_sub_cancel_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[expose] def FreePair [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (P Q : Matrix κ ι ℂ) (R : Matrix κ σ ℂ) : Prop :=
  ∀ (A B : L ι κ) (C : L σ κ) (A' B' : L ι κ) (C' : L σ κ), ∃ D : Diff,
    variation P.toLin' D = A ∧ variation Q.toLin' D = B ∧ variation R.toLin' D = C ∧
    variation (P.map conj).toLin' D = A' ∧ variation (Q.map conj).toLin' D = B' ∧
    variation (R.map conj).toLin' D = C'

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {P Q : Matrix κ ι ℂ} {R : Matrix κ σ ℂ}

theorem freePair [Fintype κ] :
    ∃ (P Q : Matrix κ ι ℂ) (R : Matrix κ σ ℂ), FreePair P Q R := by
  obtain ⟨z,hz⟩ := independent_pair (κ × (ι ⊕ ι ⊕ σ))
  let P : Matrix κ ι ℂ := .of fun i j => z (i,.inl j)
  let Q : Matrix κ ι ℂ := .of fun i j => z (i,.inr (.inl j))
  let R : Matrix κ σ ℂ := .of fun i j => z (i,.inr (.inr j))
  refine ⟨P,Q,R,?_⟩
  intro A B C A' B' C'
  let enc (a b : L ι κ) (c : L σ κ) (x : κ × (ι ⊕ ι ⊕ σ)) :=
    Sum.elim (LinearMap.toMatrix' a x.1)
      (Sum.elim (LinearMap.toMatrix' b x.1) (LinearMap.toMatrix' c x.1)) x.2
  obtain ⟨D,h₁,h₂⟩ := hz (enc A B C) (enc A' B' C')
  refine ⟨D,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [variation_matrix] <;>
    apply LinearMap.toMatrix'.injective <;> rw [LinearMap.toMatrix'_toLin'] <;> ext i j
  · exact h₁ (i,.inl j)
  · exact h₁ (i,.inr (.inl j))
  · exact h₁ (i,.inr (.inr j))
  · exact h₂ (i,.inl j)
  · exact h₂ (i,.inr (.inl j))
  · exact h₂ (i,.inr (.inr j))

theorem FreePair.first (h : FreePair P Q R) : FreeTriple P.toLin' Q.toLin' R.toLin' := by
  intro A B C
  obtain ⟨D,h1,h2,h3,_⟩ := h A B C 0 0 0
  exact ⟨D,h1,h2,h3⟩

theorem FreePair.second (h : FreePair P Q R) :
    FreeTriple (P.map conj).toLin' (Q.map conj).toLin' (R.map conj).toLin' := by
  intro A B C
  obtain ⟨D,_,_,_,h1,h2,h3⟩ := h 0 0 0 A B C
  exact ⟨D,h1,h2,h3⟩

end CriticalFeedback.Pencil
