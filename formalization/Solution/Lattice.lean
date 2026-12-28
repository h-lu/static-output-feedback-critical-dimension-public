module

public import Solution.RowReduction
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Saturated row modules over the polynomial ring

The intersection of the rational row space with the polynomial module
has torsion-free quotient. Both modules are finite free over the PID.
We lift a quotient basis linearly and use the resulting retraction to
exhibit a polynomial inverse for the completed basis matrix.
-/

public section
noncomputable section
open Matrix Polynomial Module
open scoped QuotientGroup

namespace CriticalFeedback
variable {m p N k : ℕ}

theorem embed_injective : Function.Injective embed := IsFractionRing.injective RPoly RF

theorem embed_ne_zero {x : RPoly} : embed x ≠ 0 ↔ x ≠ 0 :=
  map_ne_zero_iff embed embed_injective

@[simp] theorem embed_C (x : ℝ) : embed (C x) = algebraMap ℝ RF x :=
  (IsScalarTower.algebraMap_apply ℝ RPoly RF x).symm

namespace Lattice
abbrev Ambient (N : ℕ) := Fin N → RPoly

@[expose] def rows (R : Mat RF m N) : Submodule RPoly (Ambient N) where
  carrier := {v | inSaturation R v}
  zero_mem' := ⟨0, by rw [zero_vecMul]; ext; simp⟩
  add_mem' := by
    rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, ?_⟩
    rw [add_vecMul, ha, hb]
    ext
    simp
  smul_mem' := by
    rintro x v ⟨a, ha⟩
    refine ⟨embed x • a, ?_⟩
    rw [smul_vecMul, ha]
    ext
    simp [smul_eq_mul]

theorem quotient_torsion_free (R : Mat RF m N) :
    Module.IsTorsionFree RPoly ((Ambient N) ⧸ rows R) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r q h
  obtain ⟨v, rfl⟩ := (rows R).mkQ_surjective q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  refine or_iff_not_imp_left.mpr fun hr => ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨a, ha⟩ := h
  refine ⟨(embed r)⁻¹ • a, ?_⟩
  rw [smul_vecMul, ha]
  funext j
  simp [smul_eq_mul, inv_mul_cancel_left₀ (embed_ne_zero.mpr hr)]

/-- A linear row operation on coordinate vectors, written as a matrix
acting on the right. -/
@[expose] def rowMatrix (f : Ambient N →ₗ[RPoly] Ambient k) : Mat RPoly N k :=
  (Matrix.toLin'.symm f)ᵀ

theorem rowMatrix_apply (f : Ambient N →ₗ[RPoly] Ambient k) (v : Ambient N) :
    v ᵥ* rowMatrix f = f v := by
  rw [rowMatrix, vecMul_transpose, ← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply]

theorem split_basis (L : Submodule RPoly (Ambient N)) [Module.Free RPoly ((Ambient N) ⧸ L)]
    (hm : finrank RPoly L = m) (hp : finrank RPoly ((Ambient N) ⧸ L) = p) :
    ∃ (V : Mat RPoly m N) (T : Mat RPoly p N) (D : Mat RPoly N m) (E : Mat RPoly N p),
      (∀ v, v ∈ L ↔ ∃ a, a ᵥ* V = v) ∧ V * D = 1 ∧ V * E = 0 ∧ T * D = 0 ∧ T * E = 1 := by
  have bL := (Submodule.basisOfPid (Pi.basisFun RPoly (Fin N)) L).2
  have : Module.Free RPoly L := Module.Free.of_basis bL
  have : Module.Finite RPoly L := Module.Finite.of_basis bL
  let b := finBasisOfFinrankEq RPoly L hm
  let c := finBasisOfFinrankEq RPoly ((Ambient N) ⧸ L) hp
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective L.mkQ
    (LinearMap.range_eq_top.mpr L.mkQ_surjective)
  have hq (w : (Ambient N) ⧸ L) : L.mkQ (s w) = w := DFunLike.congr_fun hs w
  have hl (x : L) : L.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero L).mpr x.property
  let P : Ambient N →ₗ[RPoly] L :=
    (LinearMap.id - s.comp L.mkQ).codRestrict L (by
      intro v
      apply (Submodule.Quotient.mk_eq_zero L).mp
      rw [← Submodule.mkQ_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, map_sub, hq, sub_self])
  have hp₁ (x : L) : P x.val = x := by
    apply Subtype.ext
    change x.val - s (L.mkQ x.val) = x.val
    rw [hl, map_zero, sub_zero]
  have hp₂ (x : (Ambient N) ⧸ L) : P (s x) = 0 := by
    apply Subtype.ext
    change s x - s (L.mkQ (s x)) = 0
    rw [hq, sub_self]
  let V : Mat RPoly m N := Matrix.of fun i => (b i).val
  let T : Mat RPoly p N := Matrix.of fun i => s (c i)
  let D := rowMatrix (b.equivFun.toLinearMap.comp P)
  let E := rowMatrix (c.equivFun.toLinearMap.comp L.mkQ)
  have hD (v : Ambient N) : v ᵥ* D = b.equivFun (P v) := rowMatrix_apply _ _
  have hE (v : Ambient N) : v ᵥ* E = c.equivFun (L.mkQ v) := rowMatrix_apply _ _
  refine ⟨V, T, D, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      let x : L := ⟨v,hv⟩
      refine ⟨b.equivFun x, ?_⟩
      have hx := congrArg L.subtype (b.equivFun.symm_apply_apply x)
      rw [Basis.equivFun_symm_apply, _root_.map_sum] at hx
      simp only [map_smul] at hx
      rw [vecMul_eq_sum]
      exact hx
    · rintro ⟨a,rfl⟩
      rw [vecMul_eq_sum]
      exact L.sum_mem fun i _ => L.smul_mem _ (b i).property
  · apply Matrix.ext
    intro i j
    change ((b i).val ᵥ* D) j = _
    rw [hD, hp₁, Basis.equivFun_self, Matrix.one_apply]
  · apply Matrix.ext
    intro i j
    change ((b i).val ᵥ* E) j = _
    rw [hE, hl, map_zero]
    rfl
  · apply Matrix.ext
    intro i j
    change (s (c i) ᵥ* D) j = _
    rw [hD, hp₂, map_zero]
    rfl
  · apply Matrix.ext
    intro i j
    change (s (c i) ᵥ* E) j = _
    rw [hE, hq, Basis.equivFun_self, Matrix.one_apply]

theorem clear_denominators (w : Fin N → RF) :
    ∃ (b : RPoly) (v : Ambient N), b ≠ 0 ∧ embed ∘ v = embed b • w := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors RPoly) w
  have ht (i : Fin N) : ∃ a, embed a = embed b.val * w i := by
    obtain ⟨a,ha⟩ := hb i
    exact ⟨a, ha.trans (Algebra.smul_def b.val (w i))⟩
  choose v hv using ht
  exact ⟨b.val, v, mem_nonZeroDivisors_iff_ne_zero.mp b.property, funext hv⟩

theorem span_comparison {R : Mat RF m N} {V : Mat RPoly k N}
    (h : ∀ v, v ∈ rows R ↔ ∃ a, a ᵥ* V = v) :
    (∃ P : Mat RF k m, V.map embed = P * R) ∧
    (∃ Q : Mat RF m k, R = Q * V.map embed) := by
  constructor
  · have hr (i : Fin k) : ∃ a, a ᵥ* R = embed ∘ V.row i := by
      apply (h (V.row i)).mpr
      exact ⟨Pi.single i 1, by rw [single_vecMul, one_smul]⟩
    choose P hp using hr
    exact ⟨Matrix.of P, Matrix.ext fun i j => congrFun (hp i).symm j⟩
  · have hr (i : Fin m) : ∃ a, a ᵥ* V.map embed = R.row i := by
      obtain ⟨b,v,hb,he⟩ := clear_denominators (R.row i)
      have hv : v ∈ rows R :=
        ⟨Pi.single i (embed b), by rw [single_vecMul, he]⟩
      obtain ⟨a,ha⟩ := (h v).mp hv
      have he' : (embed ∘ a) ᵥ* V.map embed = embed b • R.row i := by
        rw [← he, ← ha]
        exact funext fun j => (embed.map_vecMul V a j).symm
      exact ⟨(embed b)⁻¹ • (embed ∘ a), by
        rw [smul_vecMul, he', inv_smul_smul₀ (embed_ne_zero.mpr hb)]⟩
    choose Q hq using hr
    exact ⟨Matrix.of Q, Matrix.ext fun i j => congrFun (hq i).symm j⟩

end Lattice
end CriticalFeedback
