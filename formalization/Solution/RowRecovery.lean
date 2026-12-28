module

public import Solution.BoundaryBound

/-! # Recovering a row from the two contractions and its first moment -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n a b : ℕ} {u y : ℕ → Vec n} {U Y : Vec n}

theorem vlim.wedge (hu : vlim a u U) (hy : vlim b y Y) :
    mlim (a+b) (fun i => Dilation.wedge (u i) (y i)) (Dilation.wedge U Y) := by
  intro i j
  rw [← max_self (a+b)]
  exact ((hu i).prod (hy j)).sub ((hu j).prod (hy i))

theorem vlim.variation (hu : vlim a u U) (hy : vlim b y Y) :
    mlim (max (a+a) (X.natDegree (R := ℝ)+(b+b)))
      (fun i => Dilation.variation (u i) (y i)) (Dilation.variation U Y) :=
  (hu.wedge (hu.deriv 1)).sub ((hy.wedge (hy.deriv 1)).mul (Converges.constant X))

theorem kills.scale {k : ℕ} {R S : Vec n} (h : kills R S Y k) (a : ℝ) :
    kills R S (scaleV (C a) Y) k := by
  intro j hj
  rw [deriv_scale,applyV_scaleV,applyV_scaleV,(h j hj).1,(h j hj).2,mul_zero]
  exact ⟨rfl,rfl⟩

namespace Move
variable {d : Size} {w : Fin (ell d) → ℝ} {P : RPoly} {k : ℕ}

@[expose] def rowMoment (d : Size) (w : Fin (ell d) → ℝ) (P : RPoly)
    (U Y : Vec n) (j : ℕ) :=
  momentAt d w (P * test (variation (part 0 U) (part 1 U)) (deriv Y j) (deriv (deriv Y j) 1))

theorem moment_limit {f : ℕ → RPoly} {F : RPoly} (h : PolyLimit a f F) :
    Tendsto (fun i => momentAt d w (f i)) atTop (𝓝 (momentAt d w F)) :=
  nodalMean_limit _ _ _ h

theorem rowMoment_limit (hu : vlim a u U) (hy : vlim b y Y) (P : RPoly) (j : ℕ) :
    Tendsto (fun i => rowMoment d w P (u i) (y i) j) atTop (𝓝 (rowMoment d w P U Y j)) :=
  moment_limit ((Converges.constant P).prod (((hu.part 0).variation (hu.part 1)).test
    (hy.deriv j) ((hy.deriv j).deriv 1)))

theorem rowMoment_scale (a : ℝ) :
    rowMoment d w P U (scaleV (C a) Y) k = a^2 * rowMoment d w P U Y k := by
  rw [rowMoment,rowMoment,deriv_scale,deriv_scale,test_scale_left,test_scale_right,← moment_scale,
    map_pow,sq]
  congr 1
  ring

theorem nodes.weighted_zero {f g : RPoly} (h : nodes d w) (hd : d.valid) (hm : d.moving)
    (hp : ∀ i, 0 < P.eval (w i)) (hf : grade ((ell d:ℤ)-1) f) (hg : grade ((ell d:ℤ)-1) g)
    (he : momentAt d w (P*(f^2-X*g^2)) = 0) : f = 0 ∧ g = 0 := by
  apply weightedSquare _ _ (fun i => nodeWeight d (w i) * P.eval (w i)) _ _ h.1
    (fun i => ⟨h.negative hd hm i,mul_pos (h.pos hd hm i) (hp i)⟩) hf hg
  rw [← he]
  apply sum_congr rfl
  intro i _
  simp only [nodeWeight,eval_mul,eval_sub,eval_pow,eval_X,div_eq_mul_inv]
  ring

structure RowHyp (d : Size) (w : Fin (ell d) → ℝ) (k : ℕ)
    (U Y : Vec (layout d).n) : Prop where
  iso : isometry U
  gu : gradeV (layout d).h U
  gy : gradeV (↑(2*k+yDef d:ℕ)) Y
  lower : kills (part 0 U) (part 1 U) Y k
  higher : ∀ j, k < j → rowMoment d w (weightP d) U Y j = 0

variable {U Y : Vec (layout d).n}

theorem RowHyp.scale (h : RowHyp d w k U Y) (a : ℝ) : RowHyp d w k U (scaleV (C a) Y) := by
  refine ⟨h.iso,h.gu,h.gy.scale _,h.lower.scale _,fun j hj => ?_⟩
  rw [rowMoment_scale,h.higher j hj,mul_zero]

theorem RowHyp.recover (h : RowHyp d w k U Y) (hd : d.valid) (hm : d.moving) (hw : nodes d w)
    (hp : ∀ i, 0 < P.eval (w i))
    (hr : applyV (part 0 U) (deriv Y k) = 0) (hs : applyV (part 1 U) (deriv Y k) = 0)
    (he : rowMoment d w P U Y k = 0) : Y = 0 := by
  have ht (j : ℕ) (hj : k ≤ j) : kills (part 0 U) (part 1 U) Y (j+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact h.lower.next ⟨hr,hs⟩
    | succ j hj ih =>
      obtain ⟨h₁,h₂,_⟩ := gradeTable d hd hm
      have := deficit_bounds hd hm
      have hr' : gradeV (layout d).H (part 0 U) := h.gu.part 0
      have hs' : gradeV (layout d).H' (part 1 U) := h.gu.sharpPart 1 le_rfl
      have hf := hr'.saving (j := j+1) h.gy (fun i hi => (ih i hi).1)
      have hg := hs'.saving (j := j+1) h.gy (fun i hi => (ih i hi).2)
      obtain ⟨r,s⟩ := ih j (by omega)
      obtain ⟨p,hp',he'⟩ : ∃ p : RPoly, (∀ i, 0 < p.eval (w i)) ∧ rowMoment d w p U Y j = 0 := by
        rcases hj.eq_or_lt with rfl|hj
        · exact ⟨P,hp,he⟩
        exact ⟨weightP d,hw.weight_pos hd hm,h.higher j hj⟩
      rw [rowMoment,derivativeSquare _ _ _ _ r s,← deriv_succ] at he'
      exact ih.next (hw.weighted_zero hd hm hp' (hf.mono (by omega)) (hg.mono (by omega)) he')
  apply coefficientTest _ _ _ h.iso
  intro j i hi
  exact ht (max k j) (le_max_left _ _) i (by omega)

end Move
end CriticalFeedback.Dilation

