module

public import Solution.UniformRatios

/-! # Compactness of all three column entries independently of the displacement -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {x : ℕ → Family d} {a : ℕ → ℝ} {B D H : RPoly}

@[expose] def Family.size (y : Family d) := coeffNorm y.b + coeffNorm y.c + coeffNorm y.e

theorem Family.le_size (y : Family d) :
    coeffNorm y.b ≤ y.size ∧ coeffNorm y.c ≤ y.size ∧ coeffNorm y.e ≤ y.size := by
  unfold size
  have := coeffNorm_nonneg y.b
  have := coeffNorm_nonneg y.c
  have := coeffNorm_nonneg y.e
  constructor
  · linarith
  constructor <;> linarith

theorem column_compact (hp : ∀ i, 0 < (x i).size) :
    ∃ (φ : ℕ → ℕ) (B D H : RPoly), StrictMono φ ∧
      PolyLimit (ell d) (fun i => C (x (φ i)).size⁻¹ * (x (φ i)).b) B ∧
      PolyLimit (ell d) (fun i => C (x (φ i)).size⁻¹ * (x (φ i)).c) D ∧
      PolyLimit (ell d) (fun i => C (x (φ i)).size⁻¹ * (x (φ i)).e) H := by
  obtain ⟨φ,B,hφ,hb⟩ := compact_scaled (fun i => (x i).grades.1) hp (fun i => (x i).le_size.1)
  obtain ⟨ψ,D,hψ,hc⟩ := compact_scaled (fun i => (x (φ i)).grades.2.1) (fun i => hp _)
    (fun i => (x _).le_size.2.1)
  obtain ⟨ρ,H,hρ,he⟩ := compact_scaled (fun i => (x (φ (ψ i))).grades.2.2) (fun i => hp _)
    (fun i => (x _).le_size.2.2)
  exact ⟨_,B,D,H,hφ.comp (hψ.comp hρ),hb.along (hψ.comp hρ).tendsto_atTop,
    hc.along hρ.tendsto_atTop,he⟩

theorem column_linear_limit (ha : Tendsto a atTop (𝓝 0))
    (hb : PolyLimit (ell d) (fun i => C (a i)*(x i).b) B)
    (hc : PolyLimit (ell d) (fun i => C (a i)*(x i).c) D) :
    if d.e = 1 then B+D = 0 else D+X*B = 0 := by
  have ht := (CoeffTendsto.const _ (Q d)).C_mul ha
  rw [map_zero,zero_mul] at ht
  split
  next ho =>
    apply (hb.coeffs.add hc.coeffs).unique ht
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [← mul_add,show (x i).b+(x i).c = Q d by simpa only [ite_eq_left ho] using (x i).linear]
  next ho =>
    apply (hc.coeffs.add ((CoeffTendsto.const _ X).mul hb.coeffs)).unique ht
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [mul_left_comm X,← mul_add,
      show (x i).c+X*(x i).b = Q d by simpa only [ite_eq_right ho] using (x i).linear]

theorem no_column_escape (hd : d.valid) (hm : d.moving) (ha : Tendsto a atTop (𝓝 0))
    (hb : PolyLimit (ell d) (fun i => C (a i)*(x i).b) B)
    (hc : PolyLimit (ell d) (fun i => C (a i)*(x i).c) D)
    (he : PolyLimit (ell d) (fun i => C (a i)*(x i).e) H) :
    B = 0 ∧ D = 0 ∧ H = 0 := by
  obtain ⟨w,hw⟩ := (node_range hd hm).1
  have hlin := column_linear_limit ha hb hc
  have hh (j : Fin (ell d)) : B.eval (w j) = 0 ∧ H.eval (w j) = 0 := by
    let t := w j
    have ht : t < 0 := hw.negative hd hm j
    have h₁ := (hb.at_point t).mul (hc.at_point t)
    have h₂ := (he.at_point t).pow 2
    split at hlin
    next ho =>
      have hr : B.eval t * D.eval t = -t * H.eval t ^ 2 := by
        apply tendsto_nhds_unique (h₁.congr' _) (h₂.const_mul (-t))
        refine Eventually.of_forall fun i => ?_
        have hf := (x i).node hd hm hw j
        rw [ite_eq_left ho] at hf
        simp only [eval_mul,eval_C,t]
        linear_combination (a i)^2 * hf.1
      have hs := congrArg (Polynomial.eval t) hlin
      rw [eval_add,eval_zero] at hs
      rw [show D.eval t = -B.eval t by linarith] at hr
      have hz : B.eval t = 0 := by nlinarith [mul_nonneg (neg_pos.mpr ht).le (sq_nonneg (H.eval t))]
      rw [hz,zero_mul] at hr
      exact ⟨hz,sq_eq_zero_iff.mp ((mul_eq_zero.mp hr.symm).resolve_left (neg_pos.mpr ht).ne')⟩
    next ho =>
      have hr : B.eval t * D.eval t = -H.eval t ^ 2 := by
        apply tendsto_nhds_unique (h₁.congr' _) h₂.neg
        refine Eventually.of_forall fun i => ?_
        have hf := (x i).node hd hm hw j
        rw [ite_eq_right ho] at hf
        simp only [eval_mul,eval_C,t]
        linear_combination (a i)^2 * hf.1
      have hs := congrArg (Polynomial.eval t) hlin
      rw [eval_add,eval_mul,eval_X,eval_zero] at hs
      rw [show D.eval t = -(t*B.eval t) by linarith] at hr
      have hz : H.eval t = 0 := by nlinarith [mul_nonneg (neg_pos.mpr ht).le (sq_nonneg (B.eval t))]
      rw [hz,zero_pow (by decide : 2 ≠ 0),neg_zero,mul_neg,neg_eq_zero,← mul_assoc,
        mul_comm (B.eval _),mul_assoc,← sq] at hr
      exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left ht.ne),hz⟩
  have hB := (grade.limit hb.coeffs (Eventually.of_forall fun i =>
    (x i).col.1.scale _)).eval_zero hw.1 (fun j => (hh j).1)
  have hH := (grade.limit he.coeffs (Eventually.of_forall fun i =>
    ((x i).col.2.2.1.scale _).mono (by omega : (ell d:ℤ)-1-lam d ≤ (ell d:ℤ)-1))).eval_zero
      hw.1 (fun j => (hh j).2)
  refine ⟨hB,?_,hH⟩
  split at hlin <;> simpa only [hB,zero_add,mul_zero,add_zero] using hlin

theorem column_bound (hd : d.valid) (hm : d.moving) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : Family d, y.size ≤ B := by
  apply uniform_bound
  intro x hp ht
  obtain ⟨φ,B,D,H,hφ,hb,hc,he⟩ := column_compact hp
  obtain ⟨rfl,rfl,rfl⟩ := no_column_escape hd hm (x := x ∘ φ) (ht.comp hφ.tendsto_atTop) hb hc he
  have hg := ((Converges.coeffNorm hb).add (Converges.coeffNorm hc)).add (Converges.coeffNorm he)
  simp only [coeffNorm_zero,add_zero] at hg
  apply zero_ne_one (tendsto_nhds_unique hg (tendsto_const_nhds.congr' _))
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [coeffNorm_scale,coeffNorm_scale,coeffNorm_scale,← mul_add,← mul_add,
    abs_inv,abs_of_pos (hp _)]
  exact (inv_mul_cancel₀ (hp _).ne').symm

end CriticalFeedback.Dilation.Move
