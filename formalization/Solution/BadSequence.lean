module

public import Solution.ClearedLimits

/-! # A convergent sequence of orthonormal frames with constant determinants -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback
open Reflection

namespace FracLim
variable {u v : ℕ → RRow} {U V : RRow}

theorem cross_limit (hu : ∀ j, FracLim atTop (fun i => u i j) (U j))
    (hv : ∀ j, FracLim atTop (fun i => v i j) (V j)) (j : Fin 3) :
    FracLim atTop (fun i => cross (u i) (v i) j) (cross U V j) := by
  obtain ⟨k,l,h⟩ := cross_component j
  simp only [h]
  exact ((hu k).mul (hv l)).sub ((hu l).mul (hv k))

theorem dot_limit (hu : ∀ j, FracLim atTop (fun i => u i j) (U j))
    (hv : ∀ j, FracLim atTop (fun i => v i j) (V j)) :
    FracLim atTop (fun i => dot (u i) (v i)) (dot U V) := by
  simp only [dot_three]
  exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))

theorem partials_limit {J : ℕ} {c : ℕ → Fin J → ℝ} {C₀ : Fin J → ℝ}
    (z : Fin J → ℝ) (h : ∀ j, Tendsto (fun i => c i j) atTop (𝓝 (C₀ j))) :
    FracLim atTop (fun i => partials z (c i)) (partials z C₀) :=
  sum (x := fun i j => scalar (c i j) / (tRF - scalar (z j)))
    fun j _ => (real (h j)).div (const _ _) (t_sub_ne _)

end FracLim

namespace Reflection
open CriticalFeedback.Dilation (vlim normV normV_zero)
variable {J a : ℕ}

theorem partials_zero (z : Fin J → ℝ) : partials z 0 = 0 := by simp [partials,scalar]

structure BadSequence (a J : ℕ) where
  D : Nodes J
  lam : ℝ
  s : ℕ → ℝ
  c : ℕ → ℝ
  Y : ℕ → Three a
  Z₀ : Three a
  ha : 1 ≤ a
  hd : Valid a D
  hl : admissible a lam
  bad : BadFrames a D lam s c Y
  limit : Tendsto Y atTop (𝓝 Z₀)

namespace BadSequence
variable (x : BadSequence a J)

@[expose] def subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) : BadSequence a J :=
  ⟨x.D,x.lam,x.s ∘ φ,x.c ∘ φ,x.Y ∘ φ,x.Z₀,x.ha,x.hd,x.hl,
    ⟨x.bad.1.comp hφ.tendsto_atTop,fun i => x.bad.2 (φ i)⟩,x.limit.comp hφ.tendsto_atTop⟩

@[expose] def R (i : ℕ) := rowsOn a x.D x.lam (x.s i) (x.Y i)
@[expose] def H (i : ℕ) := normal (x.R i)
@[expose] def Z (i : ℕ) := correctionZ a x.lam (x.R i)
@[expose] def M (i : ℕ) : Row := cleared (nodeProduct x.D) ∘ x.H i
@[expose] def τ (i : ℕ) := normV (x.M i)
@[expose] def Lr (i : ℕ) := Lrows a x.D x.lam (x.s i) (x.Y i)
@[expose] def Tr (i : ℕ) := Trows a x.D x.lam (x.s i) (x.Y i)
@[expose] def H₀ := cross (F a x.Z₀) (G a x.Z₀)

theorem pos (i : ℕ) : 0 < x.s i := (x.bad.2 i).1
theorem system_det (i : ℕ) : (system a x.D x.lam (x.s i)).det ≠ 0 := (x.bad.2 i).2.1
theorem constant_det (i : ℕ) : ratDet (matrix a x.D x.lam (x.s i)) (x.Y i) = scalar (x.c i) :=
  (x.bad.2 i).2.2.2
theorem s_zero : Tendsto x.s atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp x.bad.1).1
theorem pair : PairFrame a (F a x.Z₀) (G a x.Z₀) := by
  apply (frame_iff_pair x.ha _).mp
  exact stiefel_frame (compact_stiefel.isClosed.mem_of_tendsto x.limit
    (Eventually.of_forall fun i => (x.bad.2 i).2.2.1))

theorem base_limit (k : Fin 2) :
    vlim (d a) (fun i => baseRows a (x.Y i) k) (baseRows a x.Z₀ k) := by
  fin_cases k
  · exact F_limit x.ha x.limit
  exact G_limit x.ha x.limit

theorem ell_limit (r : Fin J) (l : Fin (N a)) :
    Tendsto (fun i => ell a x.D x.lam (x.s i) r l) atTop (𝓝 (rhs a x.D x.lam r l)) := by
  have h := (ell_analytic a x.D x.lam r l).continuousAt.tendsto.comp x.s_zero
  simpa only [ell,system_zero,inv_one,Matrix.one_mul,Function.comp_def] using h

theorem Lr_limit (r : Fin J) (j : Fin 3) :
    Tendsto (fun i => x.Lr i r j) atTop (𝓝 ((rhs a x.D x.lam * x.Z₀) r j)) :=
  tendsto_finsetSum univ fun l _ => (x.ell_limit r l).mul (entry_limit x.limit l j)

theorem pole_zero (k : Fin 2) (j : Fin 3) (r : Fin J) :
    Tendsto (fun i => poleCoeff a x.D x.lam (x.s i) (x.Y i) k j r) atTop (𝓝 0) := by
  have ht := (((x.s_zero.mul_const (x.D.ξ r)).mul_const
    (perp a (x.D.z r/x.lam) k)).mul (x.Lr_limit r j))
  simp only [zero_mul] at ht
  exact ht

theorem R_limit (k : Fin 2) (j : Fin 3) :
    FracLim atTop (fun i => x.R i k j) (embed (baseRows a x.Z₀ k j)) := by
  have ht := FracLim.partials_limit (c := fun i => poleCoeff a x.D x.lam (x.s i) (x.Y i) k j)
    (C₀ := 0) x.D.z (x.pole_zero k j)
  rw [partials_zero] at ht
  have he := (FracLim.polynomial ((x.base_limit k j).coeffs)).sub ht
  rw [sub_zero] at he
  exact he.congr (Eventually.of_forall fun i => (rows_formula _ _ _ _ _ _).symm)

theorem move_limit (k : Fin 2) (j : Fin 3) :
    FracLim atTop (fun i => stretch x.lam (x.R i k j))
      (embed (moveRow x.lam (baseRows a x.Z₀ k) j)) := by
  have ht := (x.R_limit k j).stretch x.hl.1.ne
  rw [stretch_eq x.hl.1.ne,stretch_embed] at ht
  rw [stretch_eq x.hl.1.ne]
  exact ht

theorem H_limit (j : Fin 3) : FracLim atTop (fun i => x.H i j) (embed (x.H₀ j)) := by
  have he := FracLim.cross_limit (u := fun i => x.R i 0) (v := fun i => x.R i 1)
    (U := embed ∘ F a x.Z₀) (V := embed ∘ G a x.Z₀) (x.R_limit 0) (x.R_limit 1) j
  rw [← map_cross] at he
  exact he

theorem response_limit (k : Fin 2) {p : RPoly}
    (he : X*p = dot x.H₀ (moveRow x.lam (baseRows a x.Z₀ k))) :
    FracLim atTop (fun i => response x.lam (x.R i) k) (embed p) := by
  have ht := (FracLim.dot_limit (u := fun i => stretch x.lam ∘ x.R i k) (v := x.H)
    (U := embed ∘ moveRow x.lam (baseRows a x.Z₀ k)) (V := embed ∘ x.H₀)
    (x.move_limit k) x.H_limit).div (.const _ tRF) tRF_ne
  rw [← map_dot,dot_symm,← he,map_mul,tRF,mul_div_cancel_left₀ _ (embed_ne_zero.mpr X_ne_zero)] at ht
  exact ht

theorem H₀_zero : x.H₀ = 0 := by
  obtain ⟨h,k,hh,hk,_,_,hp⟩ := undeformed a x.ha x.lam _ _ x.pair
  have ht := ((FracLim.const _ (embed (A a))).mul (x.response_limit 0 hh)).add
    ((FracLim.const _ (embed (B a))).mul (x.response_limit 1 hk))
  obtain ⟨c,hc⟩ := ht.real_closed (Eventually.of_forall fun i => ⟨x.c i,
    (determinant_eq x.hl.1.ne _ _ _).symm.trans (x.constant_det i)⟩)
  rw [← map_mul,← map_mul,← map_add,← embed_C] at hc
  have hn := (hp c (embed_injective hc)).2.2
  by_contra he
  have hg := cross_grade (Dilation.gradeV_nat.mpr x.pair.1) (Dilation.gradeV_nat.mpr x.pair.2.1)
  exact x.hl.2.2 _ _ x.pair _ (Dilation.gradeV_nat.mp (hg.mono (by omega))) he c hn

theorem H_clear (i : ℕ) (j : Fin 3) : clears (nodeProduct x.D) (J+2*d a) (x.H i j) :=
  normal_clear x.ha x.hd _ _ _ _

theorem M_grade (i : ℕ) : rowBound (J+2*d a) (x.M i) :=
  fun j => (x.H_clear i j).cleared.2

theorem M_eq (i : ℕ) (j : Fin 3) : embed (nodeProduct x.D) * x.H i j = embed (x.M i j) :=
  (x.H_clear i j).cleared.1

theorem M_limit : vlim (J+2*d a) x.M 0 := by
  intro j
  have ht := ((x.H_limit j).fixed (node_ne x.D) (fun i => x.H_clear i j)).cleared_limit
  rw [x.H₀_zero,Pi.zero_apply,map_zero,cleared_eq (p := 0) (by rw [mul_zero,map_zero])] at ht
  exact ht

theorem τ_zero : Tendsto x.τ atTop (𝓝 0) := by
  have ht := x.M_limit.norm
  rw [normV_zero] at ht
  exact ht

end BadSequence
end Reflection
end CriticalFeedback
