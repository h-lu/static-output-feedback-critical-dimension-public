module

public import Solution.OverlapMinors

/-! # Polynomial dependence of a row minor on a real perturbation -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation

@[expose] def polynomialPath (f : ℝ → ℝ) : Prop := ∃ p : RPoly, ∀ t, p.eval t = f t

namespace polynomialPath
variable {ι : Type} {f g : ℝ → ℝ}

theorem const (a : ℝ) : polynomialPath (fun _ => a) := ⟨C a,fun _ => eval_C⟩

theorem variable_path : polynomialPath (fun t => t) := ⟨X,fun _ => eval_X⟩

theorem add (h : polynomialPath f) (k : polynomialPath g) :
    polynomialPath (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,by simp [hp,hq]⟩

theorem mul (h : polynomialPath f) (k : polynomialPath g) :
    polynomialPath (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,by simp [hp,hq]⟩

theorem sum (s : Finset ι) {F : ℝ → ι → ℝ} (h : ∀ i, polynomialPath (fun t => F t i)) :
    polynomialPath (fun t => ∑ i ∈ s, F t i) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i,fun t => by simp only [eval_finsetSum,hp]⟩

theorem det [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    (h : ∀ i j, polynomialPath fun t => A t i j) : polynomialPath fun t => (A t).det := by
  choose p hp using h
  refine ⟨(Matrix.of p).det,fun t => ?_⟩
  change evalRingHom t _ = _
  rw [← det_map_ring]
  exact congrArg Matrix.det (Matrix.ext fun i j => hp i j t)

theorem continuous (h : polynomialPath f) : Continuous f := by
  obtain ⟨p,hp⟩ := h
  rw [← funext hp]
  exact p.continuous

theorem eventual (h : polynomialPath f) {x : ℝ} (hx : f x ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), f t ≠ 0 := by
  obtain ⟨p,hp⟩ := h
  have hn : p ≠ 0 := fun e => hx (by rw [← hp,e,eval_zero])
  simp_rw [← hp]
  exact eventually_eval_ne hn 0

theorem frame {m n : ℕ} {Y : ℝ → Mat ℝ m n}
    (h : ∀ i j, polynomialPath fun t => Y t i j) {x : ℝ} (hx : Frame (Y x)) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Frame (Y t) := by
  obtain ⟨r,hr⟩ := hx.minor_ne_zero
  have hp : polynomialPath (fun t => ((Y t).submatrix r id).det) :=
    det (A := fun t => (Y t).submatrix r id) (fun i j => h _ _)
  exact (hp.eventual (x := x) hr).mono fun _ => frame_of_submatrix (r := r)

end polynomialPath

@[expose] def pathCoeffs (f : ℝ → RPoly) := ∀ i, polynomialPath (fun t => (f t).coeff i)

namespace pathCoeffs
variable {ι : Type} {f g : ℝ → RPoly}

theorem const (p : RPoly) : pathCoeffs (fun _ => p) := fun _ => polynomialPath.const _

theorem mul (h : pathCoeffs f) (k : pathCoeffs g) : pathCoeffs (fun t => f t * g t) := by
  intro i
  simp only [coeff_mul]
  exact polynomialPath.sum _ fun j => (h j.1).mul (k j.2)

theorem prod (s : Finset ι) {F : ℝ → ι → RPoly} (h : ∀ i, pathCoeffs (fun t => F t i)) :
    pathCoeffs fun t => ∏ i ∈ s, F t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a).mul ih

theorem det [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι RPoly}
    (h : ∀ i j, pathCoeffs fun t => A t i j) : pathCoeffs fun t => (A t).det := by
  intro k
  simp only [Matrix.det_apply',finsetSum_coeff]
  apply polynomialPath.sum
  intro σ
  exact ((const _).mul (prod _ (F := fun t i => A t (σ i) i) (fun i => h (σ i) i))) k

theorem step {n : ℕ} {Y : ℝ → Vec n} (h : ∀ j, pathCoeffs fun t => Y t j)
    (q : ℝ) (i : ℕ) (j : Fin n) :
    pathCoeffs fun t => step q (Y t) i j := by
  intro k
  change polynomialPath (fun t => (dilHom (q^i) (Y t j)).coeff k)
  simp_rw [coeff_dilHom]
  exact (polynomialPath.const _).mul (h j k)

theorem common {s : Lists} {q : ℝ} {Y : ℝ → Vec s.n} {H : ℝ → Generators s.n}
    (hf : ∀ j, pathCoeffs fun t => (H t).F j) (hg : ∀ j, pathCoeffs fun t => (H t).G j)
    (hy : ∀ j, pathCoeffs fun t => Y t j) :
    pathCoeffs fun t => common s q (H t) (Y t) := by
  apply det (A := fun t => baseMat s.f s.g 0 q (H t) (Y t))
  intro i j
  simp only [baseMat,of_apply]
  by_cases hi : i.val < s.f
  · simp only [ite_eq_left hi];exact step hf q _ _
  simp only [ite_eq_right hi]
  by_cases hj : i.val < s.f+s.g
  · simp only [ite_eq_left hj];exact step hg q _ _
  simp only [ite_eq_right hj];exact hy _

end pathCoeffs
end CriticalFeedback.Dilation
