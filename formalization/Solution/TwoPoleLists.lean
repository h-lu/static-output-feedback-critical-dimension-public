module

public import Solution.SimpleResidues

/-! # Removal of both lists of simple poles -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Reflection
open CriticalFeedback.Dilation
variable {J a : ℕ} {D : Nodes J} {lam : ℝ} {k : ℤ} {f : RF}

@[expose] def shiftedNodes (D : Nodes J) (lam : ℝ) := fun i => D.z i / lam

theorem Valid.shift_inj (hd : Valid a D) (hl : lam < 0) :
    Function.Injective (shiftedNodes D lam) :=
  fun _ _ h => hd.2.1 ((div_left_inj₀ hl.ne).mp h)

theorem nodeDegree (D : Nodes J) : (nodeProduct D).natDegree = J := factors_degree D.z
theorem node_ne (D : Nodes J) : nodeProduct D ≠ 0 := (factors_monic D.z).ne_zero

theorem both_eq (D : Nodes J) (lam : ℝ) :
    bothProduct D lam = factors D.z * factors (shiftedNodes D lam) := rfl

theorem both_degree (D : Nodes J) (lam : ℝ) : (bothProduct D lam).natDegree = 2*J := by
  rw [both_eq,natDegree_mul (factors_monic _).ne_zero (factors_monic _).ne_zero,
    factors_degree,factors_degree,two_mul]

theorem both_ne (D : Nodes J) (lam : ℝ) : bothProduct D lam ≠ 0 :=
  mul_ne_zero (factors_monic _).ne_zero (factors_monic _).ne_zero

theorem factors_dilate (D : Nodes J) (hl : lam ≠ 0) :
    dilHom lam (nodeProduct D) = C (lam^J) * factors (shiftedNodes D lam) := by
  have he (i : Fin J) : dilHom lam (X-C (D.z i)) = C lam * (X-C (D.z i/lam)) := by
    rw [map_sub,dilHom_X,dilHom_C,mul_sub,← map_mul,mul_div_cancel₀ _ hl]
  rw [nodeProduct,map_prod]
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,map_pow]
  rfl

theorem both_stretch (D : Nodes J) (hl : lam ≠ 0) :
    embed (nodeProduct D) * stretchHom hl (embed (nodeProduct D)) =
    scalar (lam^J) * embed (bothProduct D lam) := by
  rw [stretch_embed,factors_dilate D hl,map_mul,← scalar_eq,mul_left_comm,both_eq,map_mul]
  rfl

theorem remove_both (hd : Valid a D) (hl : lam < 0)
    (hf : RGrade k (embed (bothProduct D lam)*f)) (h₁ : ∀ i, Res (D.z i) f 0)
    (h₂ : ∀ i, Res (D.z i/lam) f 0) : RGrade (k-2*J) f := by
  rw [both_eq,map_mul,mul_assoc] at hf
  have hg := remove_factors hd.2.1 hf fun i => by
    simpa only [mul_zero] using (h₁ i).left (Val.poly _ (factors (shiftedNodes D lam)))
  exact (remove_factors (hd.shift_inj hl) hg h₂).mono (by omega)

theorem res_first (hd : Valid a D) (hl : lam < 0) (u v : Fin J → ℝ) (i : Fin J) :
    Res (D.z i) (twoLists D lam u v) (u i) := by
  have he := Res.of_val (partials_val (z := shiftedNodes D lam)
    (fun j => ((hd.neg_div hl j).trans (hd.pos i)).ne') v)
  have ht := (partials_res hd.2.1 u i).add he
  rw [add_zero] at ht
  exact ht

theorem res_second (hd : Valid a D) (hl : lam < 0) (u v : Fin J → ℝ) (i : Fin J) :
    Res (D.z i / lam) (twoLists D lam u v) (v i) := by
  have he := Res.of_val (partials_val (z := D.z) (fun j => ((hd.neg_div hl i).trans (hd.pos j)).ne) u)
  have ht := he.add (partials_res (hd.shift_inj hl) v i)
  rw [zero_add] at ht
  exact ht

theorem twoLists_grade (D : Nodes J) (lam : ℝ) (u v : Fin J → ℝ) :
    RGrade (2*(J:ℤ)-1) (embed (bothProduct D lam) * twoLists D lam u v) := by
  rw [twoLists,both_eq,map_mul,mul_add,mul_comm (embed (factors D.z)),mul_assoc,
    mul_comm (embed (factors (shiftedNodes D lam))) (embed (factors D.z)),mul_assoc]
  apply RGrade.add
  · exact ((factors_grade _).mul (partials_grade _ _)).mono (by omega)
  exact ((factors_grade _).mul (partials_grade _ _)).mono (by omega)

theorem twoLists_unique (hd : Valid a D) (hl : lam < 0) {u v : Fin J → ℝ}
    (hf : RGrade (2*(J:ℤ)-1) (embed (bothProduct D lam)*f))
    (h₁ : ∀ i, Res (D.z i) f (u i)) (h₂ : ∀ i, Res (D.z i/lam) f (v i)) :
    f = twoLists D lam u v := by
  have hg : RGrade (2*(J:ℤ)-1) (embed (bothProduct D lam) * (f - twoLists D lam u v)) := by
    rw [mul_sub];exact hf.sub (twoLists_grade _ _ _ _)
  obtain ⟨p,hp,he⟩ := remove_both hd hl hg
    (fun i => by simpa using (h₁ i).sub (res_first hd hl u v i))
    (fun i => by simpa using (h₂ i).sub (res_second hd hl u v i))
  have hz : p = 0 := hp.resolve_right (by omega)
  exact sub_eq_zero.mp (he.symm.trans (by rw [hz,map_zero]))

end CriticalFeedback.Reflection
