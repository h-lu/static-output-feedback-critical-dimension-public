module

public import Solution.TailCounts

/-! # The difference of the vanishing orders after deleting two columns -/
public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {d : Size}

theorem pair_difference (e o n r b : ℕ) (hr : r ≤ 1) (hb : b ≤ 1)
    (he : e + (if r = 0 then 2 else 0) = (if b = 0 then 1 else 0) + (n+r))
    (ho : o + (if r = 1 then 2 else 0) = (if b = 1 then 1 else 0) + n) :
    (↑(e.choose 2 + o.choose 2 : ℕ) : ℤ) - ↑((n+r).choose 2 + n.choose 2 : ℕ) =
      (if b = r then 1 else 3 + (r:ℤ)) - n := by
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by norm_num)
  rw [Nat.cast_add,Nat.cast_add,mul_sub,mul_add,mul_add,choose2_cast,choose2_cast,choose2_cast,
    choose2_cast,Nat.cast_add]
  interval_cases r <;> interval_cases b <;> norm_num at he ho ⊢
  · rw [show (e:ℤ)=n-1 by omega,show (o:ℤ)=n by omega]
    ring
  · rw [show (e:ℤ)=n-2 by omega,show (o:ℤ)=n+1 by omega]
    ring
  · rw [show (e:ℤ)=n+2 by omega,show (o:ℤ)=n-2 by omega]
    ring
  rw [show (e:ℤ)=n+1 by omega,show (o:ℤ)=n-1 by omega]
  ring

theorem pair_orders (ho : Odd s.g → Odd (jBase s)) (ω : ℕ)
    (i j : Fin (s.g+1)) (h : i ≠ j) (hi : jIndex s ω i % 2 = s.g%2)
    (hj : jIndex s ω j % 2 = s.g%2) :
    (sameParityPairs (jIndex s ω) ((univ.erase i).erase j) : ℤ) -
      sameParityPairs (finalIndex s) univ =
      (if (jBase s-ω)%2 = s.g%2 then 1 else 3 + (↑(s.g%2:ℕ):ℤ)) - nC s := by
  have hp (p : ℕ) (hl : p ≤ 1) := count_deleted (jIndex s ω) h (s.g%2) p hi hj
  have h₀ := hp 0 (by decide)
  have h₁ := hp 1 (by decide)
  simp only [count_full,count_final ho 0 (by decide),count_final ho 1 (by decide),ite_true,
    Nat.one_ne_zero,ite_false,Nat.add_zero] at h₀ h₁
  simp only [sameParityPairs,count_final ho 0 (by decide),count_final ho 1 (by decide),
    ite_true,Nat.one_ne_zero,ite_false,Nat.add_zero]
  exact pair_difference _ _ _ _ _ (by omega) (by omega) h₀ h₁

theorem vandermondeOrders : VandermondeOrders := by
  intro d hd hm s
  have ho : Odd s.g → Odd (jBase s) := jBase_odd hd hm
  have ht : 0 < jBase s := jBase_pos hd hm
  refine ⟨ho,fun h q ω _ => tail_single h (ho (by rw [h];exact odd_one)) q ω,?_⟩
  intro ω hω A i j h hi hj
  dsimp only
  change (sameParityPairs (jIndex s ω) ((univ.erase i).erase j) : ℤ) -
    sameParityPairs (finalIndex s) univ = _
  rw [pair_orders ho ω i j h hi hj]
  interval_cases ω
  · by_cases hp : jBase s%2 = s.g%2
    · simp [hp]
    have hg : s.g%2=0 := by rw [Nat.odd_iff,Nat.odd_iff] at ho;omega
    simp only [Nat.sub_zero,ite_true,hg,Nat.cast_zero,add_zero]
  have he : (jBase s - 1)%2 = 1 - jBase s%2 := by omega
  rw [he]
  by_cases hp : jBase s%2 = s.g%2
  · rw [ite_eq_left hp,ite_eq_right (show (1:ℕ) ≠ 0 by decide),ite_eq_right (by omega)]
  rw [ite_eq_right hp,ite_eq_right (show (1:ℕ) ≠ 0 by decide),ite_eq_left (by omega)]

end CriticalFeedback.Dilation.Move

