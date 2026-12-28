module

public import Solution.BoundaryExpansion

/-! # Counting the two parity classes in the boundary determinant -/
public section
noncomputable section
open Matrix Finset
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {d : Size}

theorem jBase_odd (hd : d.valid) (hm : d.moving) :
    Odd (layout d).g → Odd (jBase (layout d)) := by
  have ha := hd.1
  have hb := hd.2.1
  simp only [Nat.odd_iff,jBase]
  rcases hm with ho|hm|hn
  · have hp := ho.2.2.2
    rw [layout_O ho];dsimp only [Size.D];omega
  · have hp := Nat.odd_iff.mp hm.2.1
    rw [layout_M hm];dsimp only [Size.D];omega
  have hp := Nat.odd_iff.mp hn.2.1
  rw [layout_N hn];dsimp only [Size.D];omega

theorem tail_single (h : s.g = 1) (ho : Odd (jBase s)) (q : ℝ) (ω : ℕ) :
    (tailMatrix s q ω).det = 0 := by
  have hj := Nat.odd_iff.mp ho
  let j : Fin (s.g+1) := ⟨1,by omega⟩
  have he : jIndex s ω j = jBase s + 1 := by simp [jIndex,j]
  apply det_eq_zero_of_column_eq_zero j
  intro i
  simp only [tailMatrix,of_apply,he,ite_eq_right (show ¬i.val+1 < s.g by omega),
    ite_eq_right (show ¬(jBase s+1)%2 = s.g%2 by omega)]

theorem count_alternating (k p : ℕ) (hp : p ≤ 1) (n : ℕ) (ho : Odd n → Odd k) :
    (∑ i : Fin n, if (k+1+i.val)%2 = p then 1 else 0) =
      n/2 + if p = 0 then n%2 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Nat.odd_iff.mp (ho odd_one)
    simp [show (k+1)%2=0 by omega,eq_comm]
  | more n ih _ =>
    have hn : Odd n → Odd k := fun h => ho (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at h;omega))
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero]
    have he (i : Fin n) : (k+1+(i.val+1+1))%2 = (k+1+i.val)%2 := by omega
    simp only [he,ih hn]
    have ha : (if (k+1)%2=p then 1 else 0) + (if (k+1+1)%2=p then 1 else 0) = 1 := by
      by_cases h : (k+1)%2=p
      · rw [ite_eq_left h,ite_eq_right (by omega)]
      rw [ite_eq_right h,ite_eq_left (by omega)]
    rw [← add_assoc]
    refine (congrArg (· + _) ha).trans ?_
    rw [show (n+2)%2=n%2 by omega]
    omega

theorem count_final (ho : Odd s.g → Odd (jBase s)) (p : ℕ) (hp : p ≤ 1) :
    (univ.filter (fun i => finalIndex s i % 2 = p)).card =
      nC s + if p = 0 then s.g%2 else 0 := by
  rw [card_filter]
  exact count_alternating _ _ hp _ ho

theorem count_full (s : Lists) (ω p : ℕ) :
    (univ.filter (fun i => jIndex s ω i % 2 = p)).card =
      (if (jBase s-ω)%2 = p then 1 else 0) +
        (univ.filter (fun i => finalIndex s i % 2 = p)).card := by
  have he (i : Fin s.g) : jIndex s ω i.succ = finalIndex s i := by
    simp [jIndex,finalIndex];omega
  have hz : jIndex s ω 0 = jBase s-ω := by simp [jIndex]
  simp only [card_filter,Fin.sum_univ_succ (n := s.g),he,hz]

theorem count_deleted {n : ℕ} (A : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) (r p : ℕ)
    (hi : A i%2 = r) (hj : A j%2 = r) :
    (((univ.erase i).erase j).filter (fun k => A k%2 = p)).card +
      (if r = p then 2 else 0) = (univ.filter (fun k => A k%2 = p)).card := by
  rw [filter_erase,filter_erase]
  let T := univ.filter (fun k => A k%2 = p)
  by_cases hr : r = p
  · have h₁ : i ∈ T := mem_filter.mpr ⟨mem_univ _,hi.trans hr⟩
    have h₂ : j ∈ T.erase i := mem_erase.mpr ⟨Ne.symm h,mem_filter.mpr ⟨mem_univ _,hj.trans hr⟩⟩
    rw [ite_eq_left hr,show (2:ℕ)=1+1 from rfl,← add_assoc,card_erase_add_one h₂,
      card_erase_add_one h₁]
  have h₁ : i ∉ T := by simp [T,hi,hr]
  have h₂ : j ∉ T := by simp [T,hj,hr]
  rw [ite_eq_right hr,erase_eq_of_notMem h₁,erase_eq_of_notMem h₂,add_zero]

end CriticalFeedback.Dilation.Move

