module

public import Solution.VandermondeOrders
public import Solution.VandermondeLimit

/-! # Limits of the signed, scaled Vandermonde ratios -/
public section
noncomputable section
open Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ} {s : Lists} {P : Prop} {f : ℝ → ℝ}

/-- A finite limit that must vanish unless P holds. -/
@[expose] def HasTailLimit (P : Prop) (f : ℝ → ℝ) : Prop :=
  ∃ c, Tendsto f (𝓝[≠] (-1)) (𝓝 c) ∧ (¬P → c = 0)

theorem HasTailLimit.zero (h : ∀ q, f q = 0) : HasTailLimit P f :=
  ⟨0,(funext h).symm ▸ (tendsto_const_nhds (x := (0:ℝ))),fun _ => rfl⟩

theorem HasTailLimit.const_mul (h : HasTailLimit P f) (a : ℝ) :
    HasTailLimit P (fun q => a*f q) := by
  obtain ⟨c,hc,hz⟩ := h
  exact ⟨_,hc.const_mul _,fun hn => by rw [hz hn,mul_zero]⟩

theorem HasTailLimit.sum {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ)
    (h : ∀ i, HasTailLimit P (F i)) : HasTailLimit P (fun q => ∑ i, F i q) := by
  choose c hc hz using h
  exact ⟨_,tendsto_finsetSum univ (fun i _ => hc i),fun hn => sum_eq_zero fun i _ => hz i hn⟩

theorem final_increasing (s : Lists) : StrictMono (finalIndex s) :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem jIndex_increasing (s : Lists) (ω : ℕ) : StrictMono (jIndex s ω) := by
  intro i j hij
  have h := Fin.lt_def.mp hij
  unfold jIndex
  split_ifs <;> omega

theorem minor_ratio {a : Fin n → ℕ} (h : StrictMono a) {t : ℤ} {r : ℕ}
    (he : t + (sameParityPairs a univ:ℤ) - sameParityPairs (finalIndex s) univ = r)
    (hr : ¬P → 0 < r) :
    HasTailLimit P (fun q => δ q^t * (shiftPowers a q).det / (vander s q).det) := by
  have ht := ((delta_limit punctured_id).pow r).mul ((punctured_id.pow (∑ i, a i)).mul
    ((vander_limit h).div (vander_limit (final_increasing s)) (vanderLead_ne (final_increasing s))))
  refine ⟨_,ht.congr' ?_,fun hp => by rw [zero_pow (hr hp).ne',zero_mul]⟩
  filter_upwards [valid_near] with q hq
  have hd := hq.delta
  have hp : δ q^r = δ q^t * δ q^sameParityPairs a univ /
      δ q^sameParityPairs (finalIndex s) univ := by
    rw [← zpow_natCast,← he,zpow_sub₀ hd,zpow_add₀ hd,zpow_natCast,zpow_natCast]
  have hv := vander_ne s hq
  rw [vander_eq,det_transpose] at hv
  rw [Pi.div_apply,hp,shiftPowers_det,vander_eq,det_transpose]
  field_simp

theorem image_succAbove (i : Fin (n+1)) : univ.image i.succAbove = univ.erase i := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨i.succAbove_ne k,mem_univ _⟩
  rw [card_image_of_injective _ (Fin.strictMono_succAbove i).injective,card_erase_of_mem
    (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  omega

theorem minor_pairs (A : Fin (n+2) → ℕ) (i : Fin (n+2)) (j : Fin (n+1)) :
    sameParityPairs (A ∘ i.succAbove ∘ j.succAbove) univ =
      sameParityPairs A ((univ.erase i).erase (i.succAbove j)) := by
  rw [pairs_image A _ ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j)).injective,
    ← image_image,image_succAbove,image_erase (Fin.strictMono_succAbove i).injective,image_succAbove]

end CriticalFeedback.Dilation.Move

