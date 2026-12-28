module

public import Solution.Cofactors
public import Solution.Projective

/-! Applying projective elimination to the complex plant coordinates. -/

public section
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback.Degree
open Elimination

variable {m p : ℕ} {R : Type}

@[expose] def assemble (s : PlantCoord m p → R) : PlantOver R m p :=
  (Matrix.of (fun i j => s (.inl (i,j))),
    Matrix.of (fun i j => s (.inr (.inl (i,j)))),
    Matrix.of (fun i j => s (.inr (.inr (i,j)))))

theorem assemble_fields (S : PlantOver ℂ m p) : assemble (fields S) = S := rfl

@[expose] def formalExtended [CommRing R] (S : PlantOver R m p) (Y : BasisMat R m p) :
    Polynomial R :=
  (Matrix.fromBlocks S.1.charmatrix ((-(S.2.1 * lower Y)).map C)
    ((-S.2.2).map C) ((upper Y).map C)).det

theorem specialize_extended [CommRing R] (S : PlantOver R m p)
    (Y : BasisMat R m p) (f : R →+* ℂ) :
    (formalExtended S Y).map f =
      extended (S.1.map f, S.2.1.map f, S.2.2.map f) (Y.map f) := by
  have hc {r c : ℕ} (A : Mat R r c) :
      (A.map C).map (Polynomial.mapRingHom f) = (A.map f).map C := by
    apply Matrix.ext; intro i j
    exact Polynomial.map_C f
  unfold formalExtended extended
  change mapRingHom f (Matrix.det _) = _
  rw [← det_map_ring, fromBlocks_map, hc, hc, hc,
    Matrix.map_neg _ (_root_.map_neg f), Matrix.map_neg _ (_root_.map_neg f),
    Matrix.map_mul, charmatrix_map]
  rfl

abbrev Param (m p : ℕ) := Family (PlantCoord m p) (Orders m (m+p))

@[expose] def universalPlant (m p : ℕ) : PlantOver (Param m p) m p :=
  assemble fun i => MvPolynomial.C (MvPolynomial.X i)

@[expose] def testPolynomial (r : Orders m (m+p)) : Polynomial (Param m p) :=
  formalExtended (universalPlant m p) (cofactorFrame MvPolynomial.X r)

theorem test_specialize (s : PlantCoord m p → ℂ) (x : Orders m (m+p) → ℂ)
    (r : Orders m (m+p)) :
    (testPolynomial (p := p) r).map ((MvPolynomial.eval x).comp (spec s)) =
      extended (assemble s) (cofactorFrame x r) := by
  let f := (MvPolynomial.eval x).comp (spec s)
  have hv : ((universalPlant m p).1.map f, (universalPlant m p).2.1.map f,
      (universalPlant m p).2.2.map f) = assemble s := by
    ext <;> simp [f, universalPlant, assemble, spec]
  have hy : (cofactorFrame MvPolynomial.X r).map f = cofactorFrame x r := by
    ext i j
    simp only [Matrix.map_apply, cofactorFrame, Matrix.of_apply]
    split <;> simp [f, spec]
  rw [testPolynomial, specialize_extended, hv, hy]

@[expose] def baseIdeal (m p : ℕ) : Ideal (Param m p) :=
  Ideal.span (Set.range (fun z : Orders m (m+p) × ℕ => (testPolynomial (p := p) z.1).coeff z.2))

theorem base_fiber (s : PlantCoord m p → ℂ) (x : Orders m (m+p) → ℂ) :
    Fiber (baseIdeal m p) s x ↔ ∀ r, extended (assemble s) (cofactorFrame x r) = 0 := by
  rw [baseIdeal, fiber_span]
  constructor
  · intro h r
    rw [← test_specialize]
    ext n
    rw [coeff_map, coeff_zero]
    exact h (r,n)
  · rintro h ⟨r,n⟩
    have hr := h r
    rw [← test_specialize] at hr
    simpa only [coeff_map, coeff_zero, RingHom.comp_apply] using congrArg (fun q => q.coeff n) hr

set_option maxHeartbeats 600000 in
theorem base_closed (m p : ℕ) :
    ∃ E : Set (MvPolynomial (PlantCoord m p) ℂ),
      ∀ S : PlantOver ℂ m p, S ∈ exceptional m p ↔
        ∀ f ∈ E, MvPolynomial.eval (fields S) f = 0 := by
  let E : Set (MvPolynomial (PlantCoord m p) ℂ) :=
    {f | ∀ S ∈ exceptional m p, MvPolynomial.eval (fields S) f = 0}
  refine ⟨E, fun S => ⟨fun hs f hf => hf S hs, fun hall => ?_⟩⟩
  by_contra hn
  have hc : ∀ s x, Fiber (baseIdeal m p) s x → ∀ t : ℂ, Fiber (baseIdeal m p) s (t • x) :=
    fun s x h t => (base_fiber _ _).mpr (cofactor_cone _ _ ((base_fiber _ _).mp h) t)
  have hz : ∀ x, Fiber (baseIdeal m p) (fields S) x → x = 0 := by
    intro x hx
    by_contra hne
    rw [base_fiber, assemble_fields] at hx
    exact hn ((exceptional_iff_cofactors S).mpr ⟨x, hne, hx⟩)
  obtain ⟨D,hd,he⟩ := separate (baseIdeal m p) hc _ hz
  apply hd (hall D ?_)
  intro T hT
  obtain ⟨x,hx,hb⟩ := (exceptional_iff_cofactors T).mp hT
  exact he (fields T) x (by rw [base_fiber, assemble_fields]; exact hb) hx

end CriticalFeedback.Degree
