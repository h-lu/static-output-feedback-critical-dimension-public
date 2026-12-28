module

public import Solution.MinorLimit

/-! # Expanding the two terminal rows and controlling all their minors -/
public section
noncomputable section
open Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists}

@[expose] def matching (s : Lists) (ω : ℕ) : Prop := (jBase s-ω)%2 = s.g%2
instance (s : Lists) (ω : ℕ) : Decidable (matching s ω) := inferInstanceAs (Decidable (_ = _ : Prop))

@[expose] def bandOrder (s : Lists) (ω : ℕ) : ℕ := if matching s ω then nC s else nD s
@[expose] def tailOrder (s : Lists) (ω : ℕ) : ℤ := 2*(nC s:ℤ)-1-bandOrder s ω

theorem tail_excess (ho : Odd s.g → Odd (jBase s)) (ω : ℕ)
    (i j : Fin (s.g+1)) (h : i ≠ j) (hi : jIndex s ω i % 2 = s.g%2)
    (hj : jIndex s ω j % 2 = s.g%2) :
    tailOrder s ω + (sameParityPairs (jIndex s ω) ((univ.erase i).erase j):ℤ) -
      sameParityPairs (finalIndex s) univ = ↑(if matching s ω then 0 else 2 : ℕ) := by
  rw [add_sub_assoc,pair_orders ho ω i j h hi hj]
  unfold tailOrder bandOrder nD nC
  by_cases hp : matching s ω
  · rw [ite_eq_left hp,ite_eq_left hp,ite_eq_left (show (jBase s-ω)%2=s.g%2 from hp)]
    omega
  rw [ite_eq_right hp,ite_eq_right hp,ite_eq_right (show ¬(jBase s-ω)%2=s.g%2 from hp)]
  omega

theorem two_row_limit {g : ℕ} (hg : 0 < g) (ω : ℕ) (A : Fin (g+1) → ℕ)
    (ha : StrictMono A) (B : ℝ → Mat ℝ (g+1) (g+1))
    (hr : ∀ q i j, B q i j = if i.val+1 < g then q^((i.val+1)*A j)
      else tailWeight s (i.val+1-g) (A j))
    (he : ∀ i j, i ≠ j → A i%2=s.g%2 → A j%2=s.g%2 →
      tailOrder s ω + (sameParityPairs A ((univ.erase i).erase j):ℤ) -
        sameParityPairs (finalIndex s) univ = ↑(if matching s ω then 0 else 2 : ℕ)) :
    HasTailLimit (matching s ω) (fun q => δ q^tailOrder s ω * (B q).det / (vander s q).det) := by
  cases g with
  | zero => omega
  | succ n =>
    have ht (q : ℝ) (i : Fin (n+2)) (j : Fin (n+1)) :
        ((B q).submatrix Fin.castSucc i.succAbove).submatrix Fin.castSucc j.succAbove =
        shiftPowers (A ∘ i.succAbove ∘ j.succAbove) q := by
      ext k l
      simp only [submatrix_apply,hr,Fin.val_castSucc,shiftPowers,of_apply,Function.comp_apply,
        ite_eq_left (show k.val+1 < n+1 by omega)]
    have h₁ (q : ℝ) (i : Fin (n+2)) : B q (Fin.last (n+1)) i = tailWeight s 1 (A i) := by
      simp [hr]
    have h₀ (q : ℝ) (i : Fin (n+2)) : B q (Fin.last n).castSucc i = tailWeight s 0 (A i) := by
      simp [hr]
    have hd (q : ℝ) :
        δ q^tailOrder s ω * (B q).det / (vander s q).det =
        ∑ i : Fin (n+2), ∑ j : Fin (n+1),
          (sign (n+1+i.val) * tailWeight s 1 (A i) *
            (sign (n+j.val)*tailWeight s 0 (A (i.succAbove j)))) *
          (δ q^tailOrder s ω * (shiftPowers (A ∘ i.succAbove ∘ j.succAbove) q).det /
            (vander s q).det) := by
      rw [det_succ_row _ (Fin.last (n+1)),Fin.succAbove_last,mul_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [det_succ_row _ (Fin.last n),Fin.succAbove_last,mul_sum,mul_sum,sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [ht,h₁,submatrix_apply,h₀,Fin.val_last,Fin.val_last]
      unfold sign
      ring
    simp only [hd]
    apply HasTailLimit.sum
    intro i
    apply HasTailLimit.sum
    intro j
    by_cases hi : A i%2 = s.g%2
    · by_cases hj : A (i.succAbove j)%2 = s.g%2
      · apply HasTailLimit.const_mul
        apply minor_ratio (r := if matching s ω then 0 else 2)
          (ha.comp ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j)))
        · rw [minor_pairs]
          exact he _ _ (i.succAbove_ne j).symm hi hj
        exact fun hp => by simp [hp]
      apply HasTailLimit.zero
      intro q
      simp [tailWeight,hj]
    apply HasTailLimit.zero
    intro q
    simp [tailWeight,hi]

theorem tail_limit (hs : s.valid) (ho : Odd s.g → Odd (jBase s)) (ω : ℕ) :
    HasTailLimit (matching s ω)
      (fun q => δ q^tailOrder s ω * (tailMatrix s q ω).det / (vander s q).det) :=
  two_row_limit hs.2.1 ω _ (jIndex_increasing s ω) (fun q => tailMatrix s q ω)
    (fun _ _ _ => rfl) (tail_excess ho ω)

end CriticalFeedback.Dilation.Move

