module

public import Solution.RootSeparation
public import Mathlib.FieldTheory.Perfect

/-! # Cancellation at ordinary roots and at the fixed point of the dilation -/

public section
noncomputable section
open Polynomial
namespace CriticalFeedback.Dilation
variable {q c : ℝ} {w f g : RPoly}

theorem eval_φ (q c : ℝ) (z : ℂ) :
    (φ q c 1).eval₂ Complex.ofRealHom z = c + q * (z-c) := by
  simp [φ]

theorem simpleSeparated.low (h : simpleSeparated q c w)
    (hf : f.natDegree < w.natDegree)
    (he : ∀ z : ℂ, w.eval₂ Complex.ofRealHom z = 0 → f.eval₂ Complex.ofRealHom z = 0) :
    f = 0 := by
  classical
  have hs := PerfectField.separable_iff_squarefree.mpr h.1
  apply (Polynomial.map_eq_zero Complex.ofRealHom).mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (w.map Complex.ofRealHom).roots.toFinset
  · intro z hz
    rw [Multiset.mem_toFinset,mem_roots h.1.ne_zero,IsRoot.def,eval_map] at hz
    rw [eval_map];exact he z hz
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map,natDegree_map]
  exact hf

theorem simpleSeparated.cancel (h : simpleSeparated q c w) (hq : q ≠ 0)
    (hf : f.natDegree < w.natDegree)
    (he : g * w.comp (φ q c 1) = w * f.comp (φ q c 1)) (hd : w ∣ f*g) : f = 0 := by
  apply h.low hf
  intro z hz
  by_contra hn
  let ψ := φ q c 1
  let y := (φ q⁻¹ c 1).eval₂ Complex.ofRealHom z
  have hy : ψ.eval₂ Complex.ofRealHom y = z := by
    rw [show y = _ from rfl,← eval₂_comp,affine_back hq,eval₂_X]
  have h₁ := congrArg (eval₂ Complex.ofRealHom y) he
  rw [eval₂_mul,eval₂_mul,eval₂_comp,eval₂_comp,hy,hz,mul_zero] at h₁
  have hw := (mul_eq_zero.mp h₁.symm).resolve_right hn
  have hc := h.2 y hw (by rw [← eval_φ];exact hy ▸ hz)
  have heq : y = z := by
    rw [show ψ = _ from rfl,eval_φ,hc,sub_self,mul_zero,add_zero] at hy
    exact hc.trans hy
  have hψ : ψ.eval₂ Complex.ofRealHom z = z := heq ▸ hy
  have hg : g.eval₂ Complex.ofRealHom z = 0 := by
    obtain ⟨p,hp⟩ := hd
    apply (mul_eq_zero.mp (show f.eval₂ Complex.ofRealHom z * g.eval₂ Complex.ofRealHom z = 0 by
      rw [← eval₂_mul,hp,eval₂_mul,hz,zero_mul])).resolve_left hn
  have hs := (separable_map Complex.ofRealHom).mp
    (PerfectField.separable_iff_squarefree.mpr h.1)
  have hp := congrArg (eval₂ Complex.ofRealHom z) (congrArg derivative he)
  rw [derivative_mul,derivative_mul] at hp
  simp only [eval₂_add,eval₂_mul,eval₂_comp,show (φ q c 1).eval₂ Complex.ofRealHom z = z from hψ,
    hz,hg,zero_mul,mul_zero,add_zero] at hp
  exact mul_ne_zero (hs.eval₂_derivative_ne_zero _ hz) hn hp.symm

end CriticalFeedback.Dilation
