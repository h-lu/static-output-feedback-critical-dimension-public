module

public import Solution.Dependence
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Polynomial scalar functions on finite coordinate spaces and their differentials. -/

public section
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace CriticalFeedback

variable {ι κ K : Type}

@[expose] def IsPoly [Field K] (f : (ι → K) → K) : Prop :=
  ∃ p : MvPolynomial ι K, ∀ x, eval x p = f x

namespace IsPoly

section
variable [Field K] {f g : (ι → K) → K}

theorem const (c : K) : IsPoly (fun _ : ι → K => c) := ⟨C c,fun _ => eval_C _⟩
theorem coord (i : ι) : IsPoly (fun x : ι → K => x i) := ⟨X i,fun _ => eval_X _⟩

theorem add (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun x => by rw [map_add, hp, hq]⟩

theorem neg (hf : IsPoly f) : IsPoly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨-p, fun x => by rw [map_neg, hp]⟩

theorem sub (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun x => by rw [map_mul, hp, hq]⟩

theorem pow (hf : IsPoly f) (n : ℕ) : IsPoly (fun x => f x ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n, fun x => by rw [map_pow, hp]⟩

theorem sum {F : (ι → K) → κ → K} (s : Finset κ) (h : ∀ i, IsPoly (fun x => F x i)) :
    IsPoly (fun x => ∑ i ∈ s, F x i) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i, fun x => by simp only [map_sum, hp]⟩

theorem prod {F : (ι → K) → κ → K} (s : Finset κ) (h : ∀ i, IsPoly (fun x => F x i)) :
    IsPoly (fun x => ∏ i ∈ s, F x i) := by
  choose p hp using h
  exact ⟨∏ i ∈ s, p i, fun x => by simp only [map_prod, hp]⟩

theorem det [Fintype κ] [DecidableEq κ] {M : (ι → K) → Matrix κ κ K}
    (h : ∀ i j, IsPoly (fun x => M x i j)) : IsPoly (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  apply sum
  intro σ
  exact (const _).mul (prod _ (fun i => h (σ i) i))

theorem comp {d : (κ → K) → ι → K} (hf : IsPoly f)
    (hd : ∀ i, IsPoly (fun x => d x i)) : IsPoly (fun x => f (d x)) := by
  obtain ⟨p,hp⟩ := hf
  choose q hq using hd
  exact ⟨aeval q p,fun x => by simp only [eval_subst,hq,hp]⟩

theorem lower [Fintype ι] [Fintype κ] {F : (ι → K) → κ → K}
    (hf : ∀ i, IsPoly (fun x => F x i)) (h : Fintype.card ι < Fintype.card κ) :
    ∃ p : MvPolynomial κ K, p ≠ 0 ∧ ∀ x, eval (F x) p = 0 := by
  choose q hq using hf
  obtain ⟨p,hp,he⟩ := lower_image q h
  exact ⟨p,hp,fun x => by simpa only [hq] using he x⟩

theorem hypersurface [Fintype ι] [Fintype κ] {F : (ι → K) → κ → K}
    (hf : ∀ i, IsPoly (fun x => F x i)) (hg : IsPoly g) (hn : ∃ x, g x ≠ 0)
    (h : Fintype.card ι ≤ Fintype.card κ) :
    ∃ p : MvPolynomial κ K, p ≠ 0 ∧ ∀ x, g x = 0 → eval (F x) p = 0 := by
  choose q hq using hf
  obtain ⟨r,hr⟩ := hg
  obtain ⟨x,hx⟩ := hn
  have hne : r ≠ 0 := fun h0 => hx (by rw [← hr, h0, map_zero])
  obtain ⟨p,hp,he⟩ := hypersurface_image q h hne
  exact ⟨p,hp,fun y => by simpa only [hq,hr] using he y⟩

end

variable [NontriviallyNormedField K] [Fintype ι] {f : (ι → K) → K}

theorem smooth (hf : IsPoly f) : ContDiff K 1 f := by
  obtain ⟨p,hp⟩ := hf
  rw [← funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply _ _ i)

theorem diff (hf : IsPoly f) : Differentiable K f :=
  hf.smooth.differentiable one_ne_zero

theorem direction (hf : IsPoly f) (v : ι → K) :
    IsPoly (fun x => fderiv K f x v) := by
  obtain ⟨p,hp⟩ := hf
  rw [← funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    change IsPoly (fun x => fderiv K (Function.const _ a) x v)
    rw [fderiv_const]
    exact const 0
  | add p q hp hq =>
    have dp := diff (f := fun x => eval x p) ⟨p,fun _ => rfl⟩
    have dq := diff (f := fun x => eval x q) ⟨q,fun _ => rfl⟩
    simp only [map_add]
    change IsPoly (fun x => fderiv K ((fun y => eval y p) + fun y => eval y q) x v)
    simp only [fderiv_add (dp _) (dq _), add_apply]
    exact hp.add hq
  | mul_X p i hp =>
    have h : IsPoly (fun x => eval x p) := ⟨p,fun _ => rfl⟩
    let L : (ι → K) →L[K] K := ContinuousLinearMap.proj i
    simp only [map_mul,eval_X]
    change IsPoly (fun x => fderiv K ((fun y => eval y p) * ⇑L) x v)
    simp only [fderiv_mul (h.diff _) (L.differentiable _), ContinuousLinearMap.fderiv,
      add_apply, smul_apply, smul_eq_mul]
    exact (h.mul (const (L v))).add ((coord i).mul hp)

end IsPoly
end CriticalFeedback
