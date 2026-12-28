module

public import Support.Classification
public import Solution.Positive

/-! The arithmetic and topological implications of §1 and the case split of §19.4. -/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback

variable {m p n : ℕ}

theorem stable_of_charpoly {A : Mat ℝ n n} (hn : 0 < n)
    (h : A.charpoly = (X + 1) ^ n) : abscissa hn A < 0 := by
  obtain ⟨z,hz,he⟩ := (greatest_abscissa hn A).1
  rw [spectrum_iff_eval, h, eval₂_pow, eval₂_add, eval₂_X, eval₂_one] at hz
  rw [← he, eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hz)]
  simp

theorem Bridge.openLoopExamples : Bridge.OpenLoopExamples := by
  intro m p hm hp
  refine ⟨stable_of_charpoly (Nat.mul_pos hm hp) ?_,
    isOpen_lt ((continuous_abscissa (Nat.mul_pos hm hp)).comp continuous_fst) continuous_const,?_⟩
  · change (-1 : Mat ℝ (m*p) (m*p)).charpoly = _
    rw [show (-1 : Mat ℝ (m*p) (m*p)) = diagonal (fun _ => (-1 : ℝ)) by
      ext i j
      by_cases h : i = j <;> simp [h], charpoly_diagonal]
    simp
  · intro S hs
    exact ⟨0, by simpa [closedLoop] using (show abscissa _ S.1 < 0 from hs)⟩

namespace Classification

theorem positive_iff (m p : ℕ) :
    positive m p ↔ min m p = 1 ∨ (min m p = 2 ∧ power m p) := by
  unfold positive power
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨h,j,_,hj⟩
    have : 0 < 2^j := pow_pos (by decide) _
    exact ⟨h,j,by omega⟩
  · rintro ⟨h,j,hj⟩
    refine ⟨h,j,?_,by omega⟩
    by_contra! he
    interval_cases j <;> norm_num at hj <;> omega

theorem arithmeticBridge : ArithmeticBridge := by
  intro m p hm hp
  have h := (Degree.parity m p hm hp).trans (positive_iff m p).symm
  exact ⟨positive_iff m p,h,Nat.not_odd_iff_even.symm.trans (not_congr h)⟩

theorem dilationResidues : DilationResidues := by
  intro m p
  constructor
  · rintro ⟨⟨a,b,e⟩,h,rfl,rfl⟩
    simp only [Dilation.Size.allowed,Dilation.Size.valid,Dilation.Size.moving,
      Dilation.Size.centered,Dilation.Size.typeM,Dilation.Size.typeN,Dilation.Size.typeO,
      Dilation.Size.m,Dilation.Size.p,Nat.even_iff,Nat.odd_iff] at *
    omega
  · intro h
    refine ⟨⟨m/2,p/2,m%2⟩,?_,by unfold Dilation.Size.m; dsimp; omega,?_⟩
    · simp only [Dilation.Size.allowed,Dilation.Size.valid,Dilation.Size.moving,
        Dilation.Size.centered,Dilation.Size.typeM,Dilation.Size.typeN,Dilation.Size.typeO,
        Dilation.Size.m,Nat.even_iff,Nat.odd_iff] at *
      omega
    · simp only [Dilation.Size.p,Nat.odd_iff] at *
      omega

theorem reflected_iff (m p : ℕ) : reflected m p ↔ m = 3 ∧ p % 4 = 3 := by
  unfold reflected
  constructor
  · rintro ⟨h,a,ha,hp⟩
    omega
  · rintro ⟨h,hp⟩
    exact ⟨h,p/4+1,by omega,by omega⟩

theorem route_large (m p : ℕ) : evenPair m p ∨ dilation m p ∨ reflected m p →
    3 ≤ m ∧ 3 ≤ p := by
  rw [dilationResidues,reflected_iff]
  unfold evenPair
  omega

theorem higher_cases (m p : ℕ) :
    4 ≤ m → 4 ≤ p → Odd m ∨ Odd p → dilation m p ∨ dilation p m := by
  rw [dilationResidues m p, dilationResidues p m]
  simp only [Nat.odd_iff,Nat.even_iff]
  omega

theorem three_cases (m p : ℕ) :
    min m p = 3 → dilation m p ∨ dilation p m ∨ reflected m p ∨ reflected p m := by
  rw [dilationResidues m p, dilationResidues p m]
  simp only [reflected_iff,Nat.odd_iff,Nat.even_iff]
  omega

theorem route_iff (m p : ℕ) :
    route m p ∨ route p m ↔
      (min m p = 2 ∧ ¬ power m p) ∨ 3 ≤ min m p := by
  have ht : two m p ∨ two p m ↔ min m p = 2 ∧ ¬ power m p := by
    unfold two power
    rcases le_total m p with h|h
    · rw [min_eq_left h, max_eq_right h]
      by_cases h' : m = p
      · subst m
        simp only [or_self]
        grind
      · grind
    · rw [min_eq_right h, max_eq_left h]
      grind
  have hu : (evenPair m p ∨ dilation m p ∨ reflected m p) ∨
      (evenPair p m ∨ dilation p m ∨ reflected p m) ↔ 3 ≤ min m p := by
    constructor
    · rintro (h|h)
      · exact le_min (route_large m p h).1 (route_large m p h).2
      · exact le_min (route_large p m h).2 (route_large p m h).1
    · intro he
      by_cases h : min m p = 3
      · have := three_cases m p h
        tauto
      have hm : 4 ≤ m := by omega
      have hp : 4 ≤ p := by omega
      by_cases ho : Odd m ∨ Odd p
      · have := higher_cases m p hm hp ho
        tauto
      exact .inl (.inl ⟨hm,hp,Nat.not_odd_iff_even.mp (fun e => ho (.inl e)),
        Nat.not_odd_iff_even.mp (fun e => ho (.inr e))⟩)
  rw [← ht,← hu]
  unfold route
  tauto

theorem completeCases : CompleteCases := by
  intro m p hm hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(arithmeticBridge m p hm hp).2.2, positive_iff, route_iff]
    by_cases h : power m p <;> simp [h] <;> omega
  · intro h
    have := (route_iff m p).mp (.inl h)
    omega
  · exact higher_cases m p
  · exact three_cases m p

end Classification
end CriticalFeedback
