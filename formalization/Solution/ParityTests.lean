module

public import Solution.ActualForms

/-! # Degree bounds under parity selection and passage to the limit in a test -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k m d π : ℕ} {r b : ℤ} {f : RPoly} {A : Form n} {Y Z : Vec n}

theorem grade.selected (h : grade r f) (hπ : π ≤ 1) :
    grade r (X^π * sqSub (parity π f)) := by
  by_cases hg : parity π f = 0
  · exact Or.inl (by rw [hg,sqSub_zero,mul_zero])
  have hs := mt sqSub_eq_zero.mp hg
  have hn : f.coeff (2*(parity π f).natDegree+π) ≠ 0 := by
    rw [← coeff_parity hπ]
    exact leadingCoeff_ne_zero.mpr hg
  have hb := le_natDegree_of_ne_zero hn
  have hf : f ≠ 0 := fun h => hn (by rw [h,coeff_zero])
  have ht := h.resolve_left hf
  right
  rw [natDegree_X_pow_mul _ hs,sqSub_degree]
  omega

theorem grade.unsquare (h : grade r (X^π * sqSub f)) (hr : r < 2*(b+1)+π) : grade b f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  have hs := mt sqSub_eq_zero.mp hf
  have hg := h.resolve_left (mul_ne_zero (pow_ne_zero _ X_ne_zero) hs)
  rw [natDegree_X_pow_mul _ hs,sqSub_degree] at hg
  exact Or.inr (by omega)

theorem evenPart_sum {ι : Type} (s : Finset ι) (p : ι → RPoly) :
    evenPart (∑ i ∈ s, p i) = ∑ i ∈ s, evenPart (p i) := by
  ext i
  simp

theorem test_even (A : Form n) (Y Z : Vec n) :
    evenPart (test A (sqV Y) (sqV Z)) = test (mpart 0 A) Y Z := by
  simp only [test,insertV,applyV,vecMul,dotProduct,mpart,parity,ite_true,
    Matrix.map_apply,sqV,Function.comp_apply,evenPart_sum,evenPart_mul,evenPart_sqSub,oddPart_sqSub,
    zero_mul,mul_zero,add_zero]

theorem test_parity (A : Form n) (Y Z : Vec n) (hπ : π ≤ 1) :
    parity π (test A (sqV Y) (sqV Z)) = test (mpart π A) Y Z := by
  interval_cases π
  · exact test_even A Y Z
  exact test_odd A Y Z

theorem grade.test_selection (h : grade r (test A (sqV Y) (sqV Z))) (hπ : π ≤ 1) (c : ℝ) :
    grade r (X^π * sqSub (test (scaleM (C c) (mpart π A)) Y Z)) := by
  have hg := (h.selected hπ).scale c
  rw [test_parity _ _ _ hπ,mul_left_comm] at hg
  rw [test_scaleM,sqSub_mul,sqSub_C]
  exact hg

theorem limit_test {M N : ℕ → Form n} {y : ℕ → Vec n} (hπ : π ≤ 1)
    (hm : mlim k N A) (hy : vlim d y Y)
    (hn : ∀ i, ∃ c : ℝ, N i = scaleM (C c) (mpart π (M i)))
    (h : ∀ i, grade r (test (M i) (sqV (y i)) (sqV (deriv (y i) 1)))) :
    grade r (X^π * sqSub (test A Y (deriv Y 1))) := by
  have ht := (CoeffTendsto.const _ (X^π)).mul (hm.test hy (hy.deriv 1)).coeffs.square
  apply grade.limit ht
  refine Eventually.of_forall fun i => ?_
  obtain ⟨c,hc⟩ := hn i
  rw [hc]
  exact (h i).test_selection hπ c

theorem limit_main_test {M : ℕ → Form n} {y : ℕ → Vec n} (hπ : π ≤ 1)
    (hm : mlim k (fun i => mpart π (M i)) A) (hy : vlim d y Y)
    (h : ∀ i, grade r (test (M i) (sqV (y i)) (sqV (deriv (y i) 1)))) :
    grade r (X^π * sqSub (test A Y (deriv Y 1))) :=
  limit_test hπ hm hy (fun _ => ⟨1,by rw [map_one,scaleM_one]⟩) h

theorem costs.test_row {V : Vec n} (h : costs A k d m V)
    (hπ : π ≤ 1) (he : ∃ c : ℝ, Y = scaleV (C c) (part π V)) (j : ℕ) :
    let T := deriv Y j
    grade ((k:ℤ)+2*d-(2*(m:ℤ)+1)-2*↑(2*j+π:ℕ)-2)
      (Dilation.test A (sqV T) (sqV (deriv T 1))) := by
  obtain ⟨c,rfl⟩ := he
  rw [deriv_scale]
  exact (h π j c hπ).2

end CriticalFeedback.Dilation
