module

public import Solution.PencilBlock

/-! # Ranks of the pencil data needed to choose plant coordinates -/

public section
noncomputable section
open Module
namespace CriticalFeedback.Pencil
variable {ι κ σ : Type} {P Q : L ι κ} {R : L σ κ}

theorem evaluated {x : Space ι} (hx : x ≠ 0) (y : Space κ) : ∃ T : L ι κ, T x = y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine ⟨(LinearMap.proj i).smulRight ((x i)⁻¹ • y),?_⟩
  exact smul_inv_smul₀ hi y

variable [Fintype ι] [Fintype κ]

theorem FreeTriple.inj (h : FreeTriple P Q R) (hk : Fintype.card ι < Fintype.card κ) :
    Function.Injective Q := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  have hs : Function.Surjective Q := by
    intro z
    obtain ⟨B,hB⟩ := evaluated hn z
    obtain ⟨D,_,hD,_⟩ := h 0 B 0
    rw [← hD,variation_apply,hx,show dv D (0 : Space κ) = 0 from funext fun _ => map_zero _,
      zero_sub] at hB
    exact ⟨-dv D x,by rw [map_neg,hB]⟩
  exact hk.not_ge (by simpa only [Space,finrank_pi] using
    LinearMap.finrank_le_finrank_of_surjective hs)

theorem FreeTriple.surj [Fintype σ] (h : FreeTriple P Q R)
    (hk : Fintype.card κ < Fintype.card ι + Fintype.card σ) :
    Function.Surjective (Q.coprod R) := by
  have hn : ¬ Function.Injective (Q.coprod R) := by
    intro hin
    have hle := LinearMap.finrank_le_finrank_of_injective hin
    exact hk.not_ge (by simpa only [Space,finrank_pi,finrank_prod] using hle)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨⟨x,y⟩,he,hne⟩ := hn
  change Q x + R y = 0 at he
  intro z
  obtain ⟨A,B,hab⟩ : ∃ (A : L ι κ) (B : L σ κ), A x + B y = z := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun e => hne (Prod.ext hx e)
      obtain ⟨B,hB⟩ := evaluated hy z
      exact ⟨0,B,by rw [LinearMap.zero_apply,zero_add,hB]⟩
    obtain ⟨A,hA⟩ := evaluated hx z
    exact ⟨A,0,by rw [LinearMap.zero_apply,add_zero,hA]⟩
  obtain ⟨D,_,rfl,rfl⟩ := h 0 A B
  rw [variation_apply,variation_apply,sub_add_sub_comm,← dv_add,he,
    show dv D (0 : Space κ) = 0 from funext fun _ => map_zero _,zero_sub] at hab
  exact ⟨-(dv D x,dv D y),by rw [map_neg];exact hab⟩

end CriticalFeedback.Pencil

