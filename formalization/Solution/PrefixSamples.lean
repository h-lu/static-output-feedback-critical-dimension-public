module

public import Solution.IsometricNormalization
public import Solution.BlockReorder
public import Solution.CenteredGrades

/-! # From adjacent prefixes to the common-list coordinates -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {s : Lists} {n k l : ℕ} {q : ℝ}

theorem common_F_eq (q : ℝ) (H : Generators s.n) :
    common s q H (step q H.F s.f) = C (sign s.g) * shiftedDet (s.f+1) q 0 H := by
  let i : Fin s.n := ⟨s.f,by unfold Lists.n;omega⟩
  let j : Fin s.n := ⟨s.f+s.g,by unfold Lists.n;omega⟩
  have hi : i.val = s.f := rfl
  have hj : j.val = s.f+s.g := rfl
  have hn : s.n = s.f+s.g+1 := rfl
  rw [shiftRows_eq]
  have he : (shiftRows (s.f+1) q H).det =
      C (sign s.g) * common s q H (step q H.F s.f) := by
    unfold common
    apply det_move _ _ i j s.g rfl
    · simp [shiftRows,of_row,hi,hj]
    intro x y h
    funext u
    simp only [shiftRows,of_apply]
    split_ifs <;> first | omega | congr 1
    all_goals omega
  rw [he,← mul_assoc,← map_mul,sign_sq,map_one,one_mul]

theorem common_G_eq (q : ℝ) (H : Generators s.n) :
    common s q H (step q H.G s.g) = shiftedDet s.f q 0 H := by
  rw [shiftRows_eq]
  apply congrArg Matrix.det
  ext i j : 1
  simp only [of_apply,shiftRows]
  have hn : s.n = s.f+s.g+1 := rfl
  split_ifs <;> first | rfl | rw [show i.val-s.f = s.g by omega]

theorem make_prefix (q : ℝ) (H : Generators s.n) {a b : ℝ} (ha : a ≠ 0) (_hb : b ≠ 0) :
    let x := makeSample s q H 1 (sign s.g/a) b⁻¹
    x.J = C a * prefixPoly (s.f+1) s.g q 0 H ∧
      x.W = C b * prefixPoly s.f (s.g+1) q 0 H := by
  have hn : sign s.g ≠ 0 := pow_ne_zero _ (by norm_num)
  dsimp only [makeSample]
  simp only [common_F_eq,common_G_eq,prefixPoly,ν_left,ν_right,Lists.pow,map_zero,
    sub_zero]
  rw [← smul_eq_C_mul (sign s.g),smul_divByMonic,smul_eq_C_mul]
  rw [← mul_assoc,← map_mul,show 1/(sign s.g/a)*sign s.g = a by field_simp,
    one_div,inv_inv]
  exact ⟨rfl,rfl⟩

theorem simultaneous_prefixes (hs : s.valid) (hn : n = s.n) (H : ℕ → Generators n)
    (hh : ∀ i, paired s.dF s.dG (H i)) {u v : ℕ → RPoly} {J W : RPoly}
    (hu : CoeffTendsto atTop u J) (hv : CoeffTendsto atTop v W)
    (hF : ∀ i, ∃ a : ℝ, a ≠ 0 ∧ u i = C a * prefixPoly (s.f+1) s.g q 0 (H i))
    (hG : ∀ i, ∃ b : ℝ, b ≠ 0 ∧ v i = C b * prefixPoly s.f (s.g+1) q 0 (H i)) :
    simultaneous s q J W := by
  subst n
  choose a ha he using hF
  choose b hb hd using hG
  let x i := makeSample s q (H i) 1 (sign s.g/a i) (b i)⁻¹
  have hx (i) : sampleAt s q (x i) := makeSample_at q (hh i) one_ne_zero
    (div_ne_zero (pow_ne_zero _ (by norm_num)) (ha i)) (inv_ne_zero (hb i))
  refine ⟨x,hx,CoeffTendsto.in_grade ?_ (Eventually.of_forall fun i =>
    grade_nat.mp ((hx i).Jgrade hs)),CoeffTendsto.in_grade ?_ (Eventually.of_forall fun i =>
    grade_nat.mp ((hx i).Wgrade hs))⟩
  · exact hu.congr (Eventually.of_forall fun i =>
      (he i).trans (make_prefix q (H i) (ha i) (hb i)).1.symm)
  · exact hv.congr (Eventually.of_forall fun i =>
      (hd i).trans (make_prefix q (H i) (ha i) (hb i)).2.symm)

end CriticalFeedback.Dilation
