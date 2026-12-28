module

public import Solution.FactorAndBack

/-! # Evaluating the exterior identity at the preceding pair of shifts -/
public section
noncomputable section
open Polynomial Matrix Finset
namespace CriticalFeedback.Dilation
variable {s : Lists} {q : ℝ} {x : Sample s}

theorem sampleAt.test (hx : sampleAt s q x) (hs : s.valid) (hq : validQ q)
    (Y Z : Vec s.n) :
    let U := covector s q x
    applyV U Y * applyV (dil q U) Z - applyV (dil q U) Y * applyV U Z =
      X * (x.J * test (MJ s q x) Y Z + x.W * test (MW s q x) Y Z) := by
  let U := covector s q x
  have he : wedge U (dil q U) = scaleM X (scaleM x.J (MJ s q x) + scaleM x.W (MW s q x)) :=
    Matrix.ext fun i j => hx.wedge_eq hs hq i j
  dsimp only
  rw [← test_wedge,he,test_scaleM,test_add,test_scaleM,test_scaleM]

theorem sampleAt.Fzero (hx : sampleAt s q x) (hs : s.valid) :
    applyV (covector s q x) x.rows.F = 0 := by
  simpa only [step_zero] using hx.F 0 hs.1

theorem sampleAt.Gzero (hx : sampleAt s q x) (hs : s.valid) :
    applyV (covector s q x) x.rows.G = 0 := by
  simpa only [step_zero] using hx.G 0 hs.2.1

theorem unshift (hq : validQ q) {n : ℕ} (Y : Vec n) : dil q⁻¹ (dil q Y) = Y :=
  funext fun i => dilHom_inv hq.ne (Y i)

theorem delForm.pairF {n k l a b : ℕ} {c : ℝ} {H : Generators n}
    (hn : n = k+l+2) (hf : gradeV a H.F) (hg : gradeV b H.G) (w : ℝ)
    {r : ℕ} (hr : r ≤ 2*k+1) :
    ∃ D : RPoly, test (delForm k l q H c) H.F (dil w H.F) = X^r * D ∧
      grade (cap a b k l + 2*a - (2*(k:ℤ)+1) - r) D := by
  let V := test (delForm k l q H c) H.F (dil w H.F)
  have h₁ : indexedRow a H.F H.F := by simpa only [step_zero] using indexedRow.step hf w 0
  have h₂ : indexedRow a H.F (dil w H.F) := indexedRow.dil hf _
  have he : X^(ν (k+2) l) ∣ (delMat k l q H H.F (dil w H.F)).det ∧
      grade (spanGrade a b (k+2) l) (delMat k l q H H.F (dil w H.F)).det :=
    del_bounds hn q hf hg (Y := H.F) (Z := dil w H.F) (p := some true) (r := some true) h₁ h₂
  have hz : X^(ν k l)*V = C c*(delMat k l q H H.F (dil w H.F)).det :=
    delForm.test_eq _ _ hn hf hg
  have hd : X^r ∣ V := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (ν k l) (X_ne_zero (R := ℝ)))).mp
    rw [hz,← pow_add]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by
      rw [show k+2 = k+1+1 from rfl,ν_left,ν_left];omega : ν k l+r ≤ ν (k+2) l)).trans he.1) _
  have hg' := he.2.scale c
  rw [← hz,show k+2 = k+1+1 from rfl,spanGrade_left,spanGrade_left,spanGrade] at hg'
  exact ⟨V /ₘ X^r,(Xpow_div hd).symm,(hg'.strip.quot hd).mono (by omega)⟩

namespace Centered

theorem unshifted_back (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    applyV (covector s q x) (dil q⁻¹ x.rows.F) =
      C ((q⁻¹)^s.f) * X^s.f * dilHom q⁻¹ (backward s q x) := by
  have he := congrArg (dilHom q⁻¹) (backward_grade hs hq hx).1
  rw [dilHom_applyV,unshift hq,map_mul,map_pow,dilHom_X,mul_pow,← map_pow] at he
  exact he.symm

theorem back_identity (hs : s.valid) (hq : validQ q) (hx : sampleAt s q x) :
    ∃ D H : RPoly, grade s.jGrade D ∧
      grade ((s.w₀:ℤ)+2*s.dF-4*s.f) H ∧
      monicBack s q x * dilHom q⁻¹ (monicBack s q x) = x.J * D + x.W * H := by
  let r := 2*s.f-1
  have hf := hs.1
  have hJ : ∃ D : RPoly, test (MJ s q x) x.rows.F (dil q⁻¹ x.rows.F) = X^r*D ∧
      grade s.jGrade D := by
    rw [hs.MJ]
    obtain ⟨D,hD,hd⟩ := delForm.pairF (q := q) (c := sign s.g*x.σ*x.α/q^s.pow)
      hs.nF hx.1.1 hx.1.2.1 q⁻¹ (r := r) (by unfold r;omega)
    refine ⟨D,hD,hd.mono ?_⟩
    rw [hs.j₀.1,hs.j₀.2,hs.j];unfold r;omega
  have hW : ∃ H : RPoly, test (MW s q x) x.rows.F (dil q⁻¹ x.rows.F) = X^r*H ∧
      grade ((s.w₀:ℤ)+2*s.dF-4*s.f) H := by
    rw [hs.MW]
    obtain ⟨H,hH,hh⟩ := delForm.pairF (q := q) (c := x.σ*x.β/q^s.pow)
      hs.nG hx.1.1 hx.1.2.1 q⁻¹ (r := r) (by unfold r;omega)
    exact ⟨H,hH,hh.mono (by rw [hs.w₀.1];unfold r;omega)⟩
  obtain ⟨D,hD,hd⟩ := hJ
  obtain ⟨H,hH,hh⟩ := hW
  have he := hx.test hs hq x.rows.F (dil q⁻¹ x.rows.F)
  dsimp only at he
  rw [hx.Fzero hs,zero_mul,zero_sub,unshifted_back hs hq hx,← (backward_grade hs hq hx).1,hD,hH] at he
  have ht : -(C ((q⁻¹)^s.f) * (backward s q x * dilHom q⁻¹ (backward s q x))) =
      x.J * D + x.W * H := by
    apply mul_left_cancel₀ (pow_ne_zero (2*s.f) (X_ne_zero (R := ℝ)))
    conv_lhs => rw [two_mul,pow_add]
    conv_rhs => rw [show 2*s.f = 1+r by unfold r;omega,pow_add,pow_one]
    linear_combination he
  let z := -(q^s.f) * (ρ s q x)⁻¹^2
  refine ⟨C z * D,C z * H,hd.scale _,hh.scale _,?_⟩
  have hz : C z * (-C ((q⁻¹)^s.f)) = C (ρ s q x)⁻¹^2 := by
    rw [← map_neg,← map_mul,← map_pow]
    unfold z
    rw [inv_pow q,neg_mul,neg_mul_neg,show q^s.f * (ρ s q x)⁻¹^2 * (q^s.f)⁻¹ =
      (ρ s q x)⁻¹^2 by rw [mul_comm (q^s.f),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hq.ne),mul_one]]
  rw [mul_left_comm x.J,mul_left_comm x.W,← mul_add,← ht,← neg_mul,← mul_assoc,hz,
    monicBack,map_mul,dilHom_C]
  ring

end Centered
end CriticalFeedback.Dilation
