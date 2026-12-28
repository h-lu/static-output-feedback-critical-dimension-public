module

public import Solution.BorderDet

/-! # Interpolating the two coefficient multipliers on the final indices of G -/
public section
noncomputable section
open Matrix Polynomial Finset
namespace CriticalFeedback.Dilation.Move
variable {n : ℕ} {s : Lists} {q : ℝ}

@[expose] def finalIndex (s : Lists) (i : Fin s.g) := jBase s+1+i.val
@[expose] def shiftPowers (a : Fin n → ℕ) (q : ℝ) : Mat ℝ n n :=
  Matrix.of fun i j => q^((i.val+1)*a j)

theorem shiftPowers_det (a : Fin n → ℕ) (q : ℝ) :
    (shiftPowers a q).det = q^(∑ j, a j) * (vandermonde (fun j => q^a j)).det := by
  rw [← det_transpose (vandermonde _),← prod_pow_eq_pow_sum,← det_mul_row]
  apply congrArg Matrix.det
  ext i j
  simp only [shiftPowers,of_apply,transpose_apply,vandermonde_apply,← pow_mul,← pow_add]
  congr 1
  ring

theorem vander_eq (s : Lists) (q : ℝ) :
    vander s q = (vandermonde (fun i => q^finalIndex s i))ᵀ := by
  ext i j
  simp only [vander,of_apply,transpose_apply,vandermonde_apply,finalIndex,← pow_mul,mul_comm]

theorem vander_ne (s : Lists) (hq : validQ q) : (vander s q).det ≠ 0 := by
  rw [vander_eq,det_transpose,det_vandermonde_ne_zero_iff]
  exact hq.powers.comp (fun i j he => Fin.ext (by unfold finalIndex at he;omega))

theorem final_det (s : Lists) (q : ℝ) :
    (shiftPowers (finalIndex s) q).det = q^(∑ j, finalIndex s j) * (vander s q).det := by
  rw [shiftPowers_det,vander_eq,det_transpose]

theorem final_det_ne (s : Lists) (hq : validQ q) : (shiftPowers (finalIndex s) q).det ≠ 0 := by
  rw [final_det]
  exact mul_ne_zero (pow_ne_zero _ hq.ne) (vander_ne s hq)

@[expose] def tailWeight (s : Lists) (m k : ℕ) : ℝ :=
  if k%2 = s.g%2 then ((k/2).descFactorial (nC s+m) : ℝ) else 0

@[expose] def fit (s : Lists) (q : ℝ) (m : ℕ) :=
  (fun i => tailWeight s m (finalIndex s i)) ᵥ* (shiftPowers (finalIndex s) q)⁻¹

@[expose] def shiftValue (s : Lists) (q : ℝ) (k : ℕ) (i : Fin s.g) := q^((i.val+1)*k)

@[expose] def remWeight (s : Lists) (q : ℝ) (m k : ℕ) :=
  tailWeight s m k - fit s q m ⬝ᵥ shiftValue s q k

theorem fit_eq (s : Lists) (hq : validQ q) (m : ℕ) :
    fit s q m ᵥ* shiftPowers (finalIndex s) q = fun i => tailWeight s m (finalIndex s i) := by
  rw [fit,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (final_det_ne s hq)),vecMul_one]

theorem remWeight_zero (hs : s.valid) (hq : validQ q) (m : ℕ) {k : ℕ} (h : jBase s < k)
    (hk : k ≤ s.dG) : remWeight s q m k = 0 := by
  have hg := hs.2.2.2
  obtain ⟨i,hi⟩ : ∃ i : Fin s.g, finalIndex s i = k := by
    unfold finalIndex
    exact ⟨⟨k-(jBase s+1),by unfold jBase at *;omega⟩,by simp only;omega⟩
  rw [← hi,remWeight]
  exact sub_eq_zero.mpr (congrFun (fit_eq s hq m) i).symm

@[expose] def crossWeight (hs : s.valid) (q : ℝ) (k : ℕ) :=
  fit s q 0 (lastIndex hs.2.1) * remWeight s q 1 k -
    fit s q 1 (lastIndex hs.2.1) * remWeight s q 0 k

theorem tail_det (hs : s.valid) (hq : validQ q) (ω : ℕ) :
    (tailMatrix s q ω).det = sign s.g * (shiftPowers (finalIndex s) q).det *
      crossWeight hs q (jBase s-ω) := by
  have hg := hs.2.1
  have hi (j : Fin s.g) : jIndex s ω j.succ = finalIndex s j := by
    simp [jIndex,finalIndex];omega
  have hk : (lastIndex hg).val+1 = s.g := Nat.sub_add_cancel hg
  have hp (j : Fin (s.g+1)) :
      tailMatrix s q ω (lastIndex hg).castSucc j = tailWeight s 0 (jIndex s ω j) := by
    simp [tailMatrix,tailWeight,hk]
  have ht (j : Fin (s.g+1)) :
      tailMatrix s q ω (Fin.last s.g) j = tailWeight s 1 (jIndex s ω j) := by
    simp [tailMatrix,tailWeight]
  have he := det_border hg _ (final_det_ne s hq) (tailMatrix s q ω) (shiftValue s q (jBase s-ω))
    (fit s q 0) (fit s q 1) (by
      intro i h
      simp only [tailMatrix,of_apply,Fin.val_castSucc,ite_eq_left h,shiftValue,jIndex,Fin.val_zero,ite_true])
    (by
      intro i h j
      simp only [tailMatrix,of_apply,Fin.val_castSucc,ite_eq_left h,hi,shiftPowers])
    (by intro j;rw [hp,hi,fit_eq s hq]) (by intro j;rw [ht,hi,fit_eq s hq])
  dsimp only at he
  rw [hp,ht,show jIndex s ω 0 = jBase s-ω by simp [jIndex]] at he
  exact he

end CriticalFeedback.Dilation.Move
