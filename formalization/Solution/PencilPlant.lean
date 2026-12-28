module

public import Solution.PencilCoordinates
public import Solution.Disk

/-!
# Testing the extended polynomial of the constructed plant

The matrix at a frame is kept in its two blocks throughout the proof.
In particular, its upper frame block may have arbitrary rank.
-/

public section
noncomputable section
open Matrix Polynomial Module
namespace CriticalFeedback.Pencil

abbrev Idx (m p : ℕ) := Fin (m*p) ⊕ Fin m
variable {m p : ℕ}

@[expose] def constantPart (S : Plant m p) (Y : BasisMat ℝ m p) : Matrix (Idx m p) (Idx m p) ℝ :=
  Matrix.fromBlocks (-S.1) (-(S.2.1 * lower Y)) (-S.2.2) (upper Y)

@[expose] def linearPart (m p : ℕ) : Matrix (Idx m p) (Idx m p) ℝ :=
  Matrix.fromBlocks 1 0 0 0

theorem extended_pencil (S : Plant m p) (Y : BasisMat ℝ m p) :
    extended S Y = (pencil (constantPart S Y) (linearPart m p)).det := by
  unfold extended pencil constantPart linearPart
  apply congrArg Matrix.det
  ext (i|i) (j|j) : 1 <;> simp [charmatrix_apply,diagonal_apply,Matrix.one_apply,sub_eq_add_neg,
    add_comm]

@[expose] def firstPart : (Idx m p → ℝ) →ₗ[ℝ] Vec (m*p) := LinearMap.funLeft ℝ ℝ Sum.inl
@[expose] def lastPart : (Idx m p → ℝ) →ₗ[ℝ] Vec m := LinearMap.funLeft ℝ ℝ Sum.inr

theorem first_surjective : Function.Surjective (firstPart (m := m) (p := p)) :=
  fun x => ⟨Sum.elim x 0,rfl⟩
theorem last_surjective : Function.Surjective (lastPart (m := m) (p := p)) :=
  fun y => ⟨Sum.elim 0 y,rfl⟩

theorem blocks_apply (S : Plant m p) (Y : BasisMat ℝ m p) (z : Idx m p → ℝ) :
    firstPart ((constantPart S Y).toLin' z) =
      -S.1.toLin' (firstPart z) + -S.2.1.toLin' ((lower Y).toLin' (lastPart z)) ∧
    lastPart ((constantPart S Y).toLin' z) =
      -S.2.2.toLin' (firstPart z) + (upper Y).toLin' (lastPart z) := by
  simp only [constantPart,toLin'_apply,fromBlocks_mulVec,neg_mulVec,← mulVec_mulVec]
  exact ⟨rfl,rfl⟩

theorem linear_apply (z : Idx m p → ℝ) :
    firstPart ((linearPart m p).toLin' z) = firstPart z ∧
    lastPart ((linearPart m p).toLin' z) = 0 := by
  simp only [linearPart,toLin'_apply,fromBlocks_mulVec,one_mulVec,zero_mulVec,add_zero]
  exact ⟨rfl,rfl⟩

theorem frame_zero {Y : BasisMat ℝ m p} (hy : Frame Y) {v : Vec m}
    (hu : (upper Y).toLin' v = 0) (hl : (lower Y).toLin' v = 0) : v = 0 := by
  apply frame_iff_injective.mp hy
  rw [mulVec_zero]
  funext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  cases i with
  | inl i => exact congrFun hu i
  | inr j => exact congrFun hl j

variable {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {P Q : E →ₗ[ℝ] F} {R : G →ₗ[ℝ] F}
    {S : Plant m p} {K : Vec (m*p) ≃ₗ[ℝ] E} {U : Vec m →ₗ[ℝ] G} {V : Vec p →ₗ[ℝ] G}

theorem Coordinates.frame_inj (h : Coordinates P Q R S K U V)
    {Y : BasisMat ℝ m p} (hy : Frame Y) :
    Function.Injective (U.comp (upper Y).toLin' + V.comp (lower Y).toLin') := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨hu,hl⟩ := h.split _ _ hz
  exact frame_zero hy hu hl

theorem Coordinates.extended [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (h : Coordinates P Q R S K U V) (hg : Good m P Q R)
    (Y : BasisMat ℝ m p) (hy : Frame Y) :
    0 < (CriticalFeedback.extended S Y).natDegree := by
  let T := U.comp (upper Y).toLin' + V.comp (lower Y).toLin'
  let π := K.toLinearMap.comp (firstPart (m := m) (p := p))
  let ρ := T.comp (lastPart (p := p))
  let J := Q.comp π + (R.comp U).comp (lastPart (p := p))
  have ht : Function.Injective T := h.frame_inj hy
  rw [extended_pencil]
  refine hg.positive _ _ J π ρ (K.surjective.comp first_surjective) ?_ ?_ ?_ ?_
  · intro z h₁ h₂
    have hl : firstPart z = 0 := K.injective (h₁.trans (map_zero K).symm)
    have hr : lastPart z = 0 := ht (h₂.trans (map_zero T).symm)
    funext i
    cases i with
    | inl j => exact congrFun hl j
    | inr j => exact congrFun hr j
  · rw [show ρ = T.comp (lastPart (p := p)) from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr last_surjective),
      LinearMap.finrank_range_of_inj ht]
    simp
  · intro z
    simp only [J,π,ρ,T,LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      (blocks_apply S Y z).1,(blocks_apply S Y z).2,h.state,map_add,h.input]
    abel
  · intro z
    simp only [J,π,LinearMap.add_apply,LinearMap.comp_apply,
      (linear_apply z).1,(linear_apply z).2,map_zero,add_zero]

theorem Good.margin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : Good m P Q R) (hm : 0 < m) (hp : 0 < p) (he : finrank ℝ E = m*p)
    (hf : finrank ℝ F = m*p + m) (hg : finrank ℝ G = m+p) : Margin m p hm hp := by
  obtain ⟨S,K,U,V,hc⟩ := h.coordinates he hf hg
  exact margin_of_extended_degree hm hp S (hc.extended h)

end CriticalFeedback.Pencil

