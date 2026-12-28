module

public import Solution.UniformSeparation

/-! # The polynomial difference quotient at a reflection -/
public section
noncomputable section
open Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {q : ℝ}

@[simp] theorem coeff_dilHom (q : ℝ) (f : RPoly) (i : ℕ) :
    (dilHom q f).coeff i = q^i * f.coeff i := by
  rw [dilHom_def,dilate_expansion q (le_refl _),finsetSum_coeff,sum_eq_single i]
  · rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ h
    rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right h.symm,zero_mul]
  · intro h
    rw [mem_range] at h
    rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),mul_zero]

theorem grade.dilHom {e : ℤ} {p : RPoly} (hp : grade e p) (q : ℝ) :
    grade e (Dilation.dilHom q p) := by
  rcases hp with rfl|hp
  · exact Or.inl (map_zero _)
  right
  apply le_trans _ hp
  rw [Nat.cast_le,natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_dilHom,coeff_eq_zero_of_natDegree_lt hj,mul_zero]

theorem grade.sub {e : ℤ} {p f : RPoly} (hp : grade e p) (hf : grade e f) :
    grade e (p-f) := by
  simpa [sub_eq_add_neg] using hp.add (hf.scale (-1))

@[simp] theorem coeff_div_X (f : RPoly) (j : ℕ) :
    (f /ₘ X).coeff j = f.coeff (j+1) := by
  simpa using coeff_divByMonic_X_sub_C_rec f 0 j

theorem even_dil (q : ℝ) (f : RPoly) :
    evenPart (dilHom q f) = dilHom (q^2) (evenPart f) := by
  ext i
  simp [pow_mul]

theorem odd_dil (q : ℝ) (f : RPoly) :
    oddPart (dilHom q f) = C q * dilHom (q^2) (oddPart f) := by
  ext i
  simp only [coeff_oddPart,coeff_dilHom,coeff_C_mul,pow_succ,pow_mul]
  ring

theorem validQ.sq_ne (h : validQ q) : q^2 ≠ 1 := by
  intro e
  have he := h.powers (a₁ := 2) (a₂ := 0) (by simpa using e)
  omega

@[expose] def slope (q : ℝ) (f : RPoly) : RPoly :=
  C (δ q)⁻¹ * (dilHom (q^2) f - f)

theorem coeff_slope (hq : validQ q) (p : RPoly) (k : ℕ) :
    (slope q p).coeff k = (∑ i ∈ range k, (q^2)^i) * p.coeff k := by
  rw [slope,coeff_C_mul,coeff_sub,coeff_dilHom,geom_sum_eq hq.sq_ne,δ]
  ring

theorem coeff_X_derivative (f : RPoly) (k : ℕ) :
    (X * derivative f).coeff k = (k:ℝ)*f.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

variable {v : ℕ → ℝ} {u : ℕ → RPoly} {p : RPoly}

theorem dilate_limit {a : ℝ} (ht : Tendsto v atTop (𝓝 a)) (hu : CoeffTendsto atTop u p) :
    CoeffTendsto atTop (fun i => dilHom (v i) (u i)) (dilHom a p) := by
  intro j
  simp only [coeff_dilHom]
  exact (ht.pow j).mul (hu j)

theorem slope_limit (hq : ∀ i, validQ (v i)) (ht : Tendsto v atTop (𝓝 (-1)))
    (hu : CoeffTendsto atTop u p) :
    CoeffTendsto atTop (fun i => slope (v i) (u i)) (X * derivative p) := by
  intro k
  simp only [coeff_slope (hq _),coeff_X_derivative]
  have he : (k:ℝ) = ∑ i ∈ range k, ((-1:ℝ)^2)^i := by simp
  rw [he]
  exact (tendsto_finsetSum _ fun i _ => (ht.pow 2).pow i).mul (hu k)

end CriticalFeedback.Dilation
