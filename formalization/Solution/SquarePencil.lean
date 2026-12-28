module

public import Solution.Positive
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two ways a square linear pencil can be constant

A zero determinant gives a polynomial chain of vectors. A nonzero constant
gives nilpotence of the linear coefficient after division by the constant
matrix. Both statements concern the entire determinant polynomial.
-/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Pencil
variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] def pencil (A B : Matrix ι ι ℝ) : Matrix ι ι RPoly :=
  A.map C + (X : RPoly) • B.map C

theorem coeff_constant_mul (A : Matrix ι ι ℝ) (v : ι → RPoly) (n : ℕ) (i : ι) :
    ((A.map C *ᵥ v) i).coeff n = A.toLin' (fun j => (v j).coeff n) i := by
  simp only [mulVec,dotProduct,finsetSum_coeff,Matrix.map_apply,coeff_C_mul,toLin'_apply]

theorem singular_chain {A B : Matrix ι ι ℝ} (h : (pencil A B).det = 0) :
    ∃ v : ℕ → ι → ℝ, v ≠ 0 ∧ A.toLin' (v 0) = 0 ∧
      ∀ k, A.toLin' (v (k+1)) + B.toLin' (v k) = 0 := by
  obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [pencil,add_mulVec,smul_mulVec] at hz
  let v (k : ℕ) (j : ι) := (w j).coeff k
  have he (i : ι) (k : ℕ) := congrArg (fun f : RPoly => f.coeff k) (congrFun hz i)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeff_add,coeff_constant_mul,
    Pi.zero_apply,coeff_zero] at he
  refine ⟨v,?_,?_,?_⟩
  · intro e
    apply hw
    funext i
    ext k
    rw [Pi.zero_apply,coeff_zero]
    exact congrFun (congrFun e k) i
  · funext i
    simpa only [coeff_X_mul_zero,add_zero,Pi.zero_apply,v] using he i 0
  · intro k
    funext i
    simpa only [coeff_X_mul,coeff_constant_mul,Pi.add_apply,Pi.zero_apply,v] using he i (k+1)

theorem nil_of_reversed {N : Matrix ι ι ℝ} (h : N.charpolyRev = 1) :
    IsNilpotent N := by
  have he : N.charpoly = X ^ N.charpoly.natDegree := by
    rw [← N.reverse_charpoly,reverse] at h
    have h' := congrArg (reflect N.charpoly.natDegree) h
    rwa [reflect_reflect,reflect_one] at h'
  have hn := N.aeval_self_charpoly
  rw [he,map_pow,aeval_X] at hn
  exact ⟨_,hn⟩

theorem constant_nil {A B : Matrix ι ι ℝ} (h : (pencil A B).det ≠ 0)
    (hd : (pencil A B).det.natDegree = 0) :
    ∃ N : Module.End ℝ (ι → ℝ), IsNilpotent N ∧
      ∀ x, A.toLin' (N x) = B.toLin' x := by
  have he : (pencil A B).det = C A.det := by
    have he' : (evalRingHom 0).mapMatrix (pencil A B) = A := by
      ext i j
      simp [pencil]
    have h' := eq_C_of_natDegree_eq_zero hd
    rw [coeff_zero_eq_eval_zero,← coe_evalRingHom,RingHom.map_det,he'] at h'
    exact h'
  rw [he] at h
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun e => h (by rw [e,map_zero]))
  let N := A⁻¹ * B
  have hn : A * N = B := by rw [show N = A⁻¹ * B from rfl,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A ha,Matrix.one_mul]
  have hfac : A.map C * (1 - (X : RPoly) • (-N).map C) = pencil A B := by
    rw [Matrix.map_neg _ (map_neg C),Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
      Matrix.mul_neg,← Matrix.map_mul,hn,smul_neg,sub_neg_eq_add]
    rfl
  have hr : (-N).charpolyRev = 1 := by
    apply mul_left_cancel₀ h
    rw [mul_one,charpolyRev,RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.det_mul,hfac,he,
      RingHom.map_det,RingHom.mapMatrix_apply]
  have hn' : IsNilpotent N := by simpa using (nil_of_reversed hr).neg
  obtain ⟨k,hk⟩ := hn'
  exact ⟨N.toLin',⟨k,by rw [← Matrix.toLin'_pow,hk,map_zero]⟩,fun x => by
    rw [← LinearMap.comp_apply,← Matrix.toLin'_mul,hn]⟩

end CriticalFeedback.Pencil

