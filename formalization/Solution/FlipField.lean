module

public import Solution.Cofactor

/-! # Reflection of rational functions and the leading coefficient of a norm -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation

theorem flip_embed (p : RPoly) : flipHom (embed p) = embed (p.comp (-X)) := by
  rw [flipHom,twisted_embed]
  simp [φ]

theorem flip_twice (x : RF) : flipHom (flipHom x) = x := by
  induction x using RatFunc.induction_on with
  | f p q _ =>
    change flipHom (flipHom (embed p / embed q)) = embed p / embed q
    simp only [map_div₀,flip_embed,comp_assoc,neg_comp,X_comp,neg_neg,comp_X]

theorem flip_poly_ne {p : RPoly} (h : p ≠ 0) : p.comp (-X) ≠ 0 :=
  embed_ne_zero.mp (by rw [← flip_embed]
                       exact (map_ne_zero_iff _ flipHom.injective).mpr (embed_ne_zero.mpr h))

theorem flip_degree (p : RPoly) : (p.comp (-X)).natDegree = p.natDegree := by
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one]

theorem flip_leading (p : RPoly) :
    (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1)^p.natDegree := by
  rw [leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X]

theorem norm_ne_neg_one (x : RF) : x * flipHom x ≠ -1 := by
  induction x using RatFunc.induction_on with
  | f p q hq =>
    change embed p / embed q * flipHom (embed p / embed q) ≠ -1
    intro he
    have hp : p ≠ 0 := fun h => by simp [h] at he
    rw [map_div₀,flip_embed,flip_embed,div_mul_div_comm,← map_mul,← map_mul,
      div_eq_iff (embed_ne_zero.mpr (mul_ne_zero hq (flip_poly_ne hq))),neg_one_mul,
      ← map_neg] at he
    have h := embed_injective he
    have hd := congrArg natDegree h
    rw [natDegree_neg,natDegree_mul hp (flip_poly_ne hp),natDegree_mul hq (flip_poly_ne hq),
      flip_degree,flip_degree] at hd
    have hl := congrArg leadingCoeff h
    rw [leadingCoeff_neg,leadingCoeff_mul,leadingCoeff_mul,flip_leading,flip_leading,
      show p.natDegree = q.natDegree by omega,← mul_assoc,← mul_assoc,← neg_mul] at hl
    have hb := mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))) hl
    nlinarith [mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hq)]

theorem norm_pair_ne {x y : RF} (h : x ≠ 0 ∨ y ≠ 0) :
    x * flipHom x + y * flipHom y ≠ 0 := by
  by_cases hy : y = 0
  · simp only [hy,zero_mul,add_zero]
    have hx := h.resolve_right (not_ne_iff.mpr hy)
    exact mul_ne_zero hx ((map_ne_zero_iff _ flipHom.injective).mpr hx)
  intro he
  apply norm_ne_neg_one (x/y)
  rw [map_div₀,div_mul_div_comm,div_eq_iff (mul_ne_zero hy
    ((map_ne_zero_iff _ flipHom.injective).mpr hy)),neg_one_mul]
  exact eq_neg_of_add_eq_zero_left he

theorem flip_mulVec {n m : ℕ} (A : Mat RF n m) (x : Fin m → RF) :
    flipHom ∘ (A *ᵥ x) = A.map flipHom *ᵥ (flipHom ∘ x) := by
  funext i
  simp [mulVec,dotProduct,map_sum]

theorem flip_twice_matrix {n m : ℕ} (A : Mat RF n m) : (A.map flipHom).map flipHom = A :=
  Matrix.ext fun _ _ => flip_twice _

end CriticalFeedback.Dilation
