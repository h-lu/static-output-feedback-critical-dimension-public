module

public import Solution.MaximalRootPairs

/-! # A nonzero alternant and the unbalanced trace equation -/
public section
noncomputable section
open Polynomial Finset
namespace CriticalFeedback.Reflection
open scoped Classical
variable {a m q : ℕ} {e : Grades} {D P : CPoly} {α : Fin q → ℂ} {u v : Fin q → ℕ}

theorem alternant_poly (a : ℕ) (e : Grades) : IsPoly (alternant a e) := by
  unfold alternant
  apply IsPoly.det
  intro i j
  simp only [Matrix.of_apply]
  by_cases h : j.val = e.ℓ
  · simp only [ite_eq_left h];exact (IsPoly.coord _).pow _
  simp only [ite_eq_right h];exact (IsPoly.coord _).pow _

theorem alternant_exists (ha : 1 ≤ a) (hg : e.ok a) : ∃ α, alternant a e α ≠ 0 := by
  have hb : e.ℓ < r a := by
    obtain ⟨_,_,_⟩ := hg
    unfold r d at *
    omega
  let u : Fin (e.ℓ+1) → ℕ := fun i => if i.val = e.ℓ then 2*r a else 2*i.val
  let y := fun i : Fin (e.ℓ+1) => (2 : ℂ)^u i
  have hy : Function.Injective y := by
    intro i j h
    have he : (2 : ℕ)^u i = 2^u j := by unfold y at h;exact_mod_cast h
    have hi := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he
    apply Fin.ext
    change u i = u j at hi
    unfold u at hi
    split_ifs at hi <;> omega
  refine ⟨fun i => 2^i.val,?_⟩
  rw [alternant,← Matrix.det_transpose]
  convert Matrix.det_vandermonde_ne_zero_iff.mpr hy using 2
  ext i j
  rw [Matrix.transpose_apply,Matrix.of_apply,Matrix.vandermonde_apply]
  unfold y u
  split <;> rw [← pow_mul,← pow_mul,mul_comm]

@[expose] def signedSum (u v : Fin q → ℕ) (x : Fin q → ℂ) :=
  ∑ i, ((u i : ℂ)-v i)*x i

theorem signed_poly (u v : Fin q → ℕ) : IsPoly (signedSum u v) :=
  IsPoly.sum _ (fun i => (IsPoly.const _).mul (IsPoly.coord i))

theorem signed_nonzero (h : u ≠ v) : ∃ x, signedSum u v x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨Pi.single i 1,?_⟩
  rw [signedSum,sum_eq_single i]
  · simpa [sub_ne_zero] using hi
  · intro j _ hj;simp [hj]
  simp

end CriticalFeedback.Reflection
