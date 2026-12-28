module

public import Solution.MarkGrades

/-! # Coefficients of the two markers and the lifted determinant -/

public section
noncomputable section
open Matrix Finset Polynomial
namespace CriticalFeedback.Dilation
open Bridge
variable {s n : ℕ} {d : Size} {l : Block} {q c : ℝ} {G : Graph}

@[expose] def signedH (n : ℕ) (q c : ℝ) (G : Graph) :=
  diagSign n * hankel n G.b q c

@[expose] def cutH (s : ℕ) (q c : ℝ) (G : Graph) :=
  lowerCorner (signedH (s+1) q c G)

theorem corner_as_sum (s : ℕ) (q c : ℝ) (G : Graph) :
    markedCorner s q c G =
      ∑ j ∈ range (s+1), ∑ u ∈ range (s+1-j),
        C (C (sg (j+u) * Marks.grouped (cutH s q c G) j u) * X^u) * X^j := by
  have h := Marks.expand (cutH s q c G) (C.comp C) (-X) (C (-X)) 1
  refine Eq.trans ?_ (h.trans ?_)
  · unfold markedCorner
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [of_apply,RingHom.comp_apply,Matrix.one_apply,one_mul,cutH,signedH,map_neg,map_mul]
    ring
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
  simp only [RingHom.comp_apply,sg,sign,map_pow,map_neg,map_one,map_mul,one_pow,mul_one,
    pow_add]
  rw [← neg_one_mul (X : Polynomial (Polynomial RF)),mul_pow,
    ← neg_one_mul (C X : Polynomial (Polynomial RF)),mul_pow]
  ring

theorem marked_coeff (s : ℕ) (q c : ℝ) (G : Graph) (j u : ℕ) (h : j+u ≤ s) :
    ((markedCorner s q c G).coeff j).coeff u =
      sg (j+u) * Marks.grouped (cutH s q c G) j u := by
  rw [corner_as_sum]
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp only [↓reduceIte,coeff_C_mul_X_pow,sum_ite_eq,mem_range,ite_eq_left (show u < s+1-j by omega)]
  intro k _ hk
  simp [Ne.symm hk]

theorem term_eq (s : ℕ) (q c : ℝ) (G : Graph) (j u : ℕ) (h : j+u ≤ s) :
    termCoefficient s q c G j u =
      sg (j+u) * (twist q c 1 (embed G.w) * t^u * Marks.grouped (cutH s q c G) j u) := by
  rw [termCoefficient,marked_coeff _ _ _ _ _ _ h,mul_left_comm]

theorem term_zero (s : ℕ) (q c : ℝ) (G : Graph) (u : ℕ) (h : u ≤ s) :
    termCoefficient s q c G 0 u = if u = 0 then twist q c 1 (embed G.w) else 0 := by
  rw [term_eq _ _ _ _ _ _ (by omega),Marks.grouped_zero]
  split_ifs with hu
  · subst u
    simp [sg,sign]
  simp

theorem term_grade (hl : l.r = s+1) (hq : q ≠ 0) (hg : minorGrade d l q c G)
    (j u : ℕ) (h : j+u ≤ s) :
    RGrade (termBound d l j u) (termCoefficient s q c G j u) := by
  rw [term_eq _ _ _ _ _ _ h]
  apply RGrade.scale
  simpa only [termBound,Nat.cast_one,mul_one,cutH,signedH] using
    (corner_window hq hl c G).weighted hq hg j u

theorem lifted_sum (M : Mat RF n n) :
    liftedDet (M + t • subdiags n 0) =
      ∑ j ∈ range (n+1), ∑ u ∈ range (n+1-j),
        t^(n-j-u) * coverHom (t^u * Marks.grouped M j u) := by
  have h := Marks.expand M coverHom 1 cover t
  refine Eq.trans ?_ (h.trans ?_)
  · unfold liftedDet
    rw [subst_cover]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply,of_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      map_add,map_mul,cover_t,one_mul]
    ring
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
  rw [map_mul,map_pow,cover_t,one_pow,one_mul]
  ring

theorem cutH_eq (s : ℕ) (q c : ℝ) (G : Graph) :
    lowerCorner (bigH (s+1) q c G) = cutH s q c G + t • subdiags s 0 := by
  apply Matrix.ext
  intro i j
  simp [lowerCorner,bigH,cutH,signedH,subdiags]

end CriticalFeedback.Dilation
