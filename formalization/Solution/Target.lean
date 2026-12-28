module

public import Solution.Block
public import Solution.Descent

/-!
# The target equations in Plücker coordinates

We clear the characteristic determinant in a Schur identity. An expansion
in ordered minors, followed by sorting, then gives linear forms over the
original field. Clearing the factor is reversible even at a singular upper
block, since it is a power of a monic polynomial independent of the plane.
-/

public section
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace CriticalFeedback

variable {m p N : ℕ} {F G : Type} [Field F] [Field G]

@[expose] def plantMap (S : PlantOver F m p) (f : F →+* G) : PlantOver G m p :=
  (S.1.map f, S.2.1.map f, S.2.2.map f)

theorem map_constant_matrix {r c : ℕ} (A : Mat F r c) (f : F →+* G) :
    (A.map C).map (Polynomial.mapRingHom f) = (A.map f).map C := by
  apply Matrix.ext; intro i j
  exact Polynomial.map_C f

theorem extended_map (S : PlantOver F m p) (Y : BasisMat F m p) (f : F →+* G) :
    extended (plantMap S f) (Y.map f) = (extended S Y).map f := by
  unfold extended plantMap
  change _ = mapRingHom f (Matrix.det _)
  rw [← det_map_ring, fromBlocks_map, map_constant_matrix, map_constant_matrix,
    map_constant_matrix, Matrix.map_neg _ (_root_.map_neg f), Matrix.map_neg _ (_root_.map_neg f),
    Matrix.map_mul, charmatrix_map]
  rfl

theorem planeDet_map (V : Mat (Polynomial F) m N) (Y : Mat F N m) (f : F →+* G) :
    planeDet (V.map (Polynomial.map f)) (Y.map f) = (planeDet V Y).map f := by
  unfold planeDet
  change _ = mapRingHom f (Matrix.det _)
  rw [← det_map_ring, Matrix.map_mul, map_constant_matrix]
  rfl

theorem planeDet_mul (V : Mat (Polynomial F) m N) (Y : Mat F N m) (D : Mat F m m) :
    planeDet V (Y * D) = C D.det * planeDet V Y := by
  rw [planeDet, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.det_mul, det_map_ring, mul_comm]
  rfl

theorem planeDet_expand (V : Mat (Polynomial F) m N) (Y : Mat F N m) :
    planeDet V Y = ∑ r : Fin m → Fin N, (Y.submatrix r id).det • (∏ i, V i (r i)) := by
  rw [planeDet, det_mul_expand_rows]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [submatrix_map, det_map_ring, mul_comm, C_mul']

theorem extended_ordered (S : PlantOver F m p) :
    ∃ a : (Fin m → Fin (m+p)) → Polynomial F,
      ∀ Y, extended S Y = ∑ r, (Y.submatrix r id).det • a r := by
  let f := LinearMap.mulLeft F (S.1.charpoly ^ m)
  have hi : Function.Injective f :=
    fun _ _ => mul_left_cancel₀ (pow_ne_zero _ S.1.charpoly_monic.ne_zero)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨fun r => g (S.1.charpoly * ∏ i, transferRows S i (r i)), fun Y => ?_⟩
  have ht : g (S.1.charpoly ^ m * extended S Y) = extended S Y :=
    DFunLike.congr_fun hg (extended S Y)
  rw [← ht, extended_scaled, planeDet_expand, Finset.mul_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, map_smul]

namespace Degree

theorem ordered_as_form (r : Fin m → Fin N) :
    ∃ a : Pivot m N → F, ∀ Y : Mat F N m,
      (Y.submatrix r id).det = ∑ I, a I * plucker Y I := by
  by_cases hr : Function.Injective r
  · let I : Pivot m N :=
      ⟨_, (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)⟩
    let s : F := ↑(↑(Equiv.Perm.sign (Tuple.sort r)) : ℤ)
    have hs : s ≠ 0 := sign_cast_ne_zero _
    refine ⟨fun J => if J = I then s⁻¹ else 0, ?_⟩
    intro Y
    have hi : plucker Y I = s * (Y.submatrix r id).det := sorted_minor _ _
    simp [ite_mul, hi, inv_mul_cancel_left₀ hs]
  · exact ⟨0, fun Y => by simp [det_submatrix_repeated _ hr]⟩

theorem forms_of_extended (S : PlantOver F m p) :
    ∃ H : Forms F m (m+p) (m*p+1), ∀ Y : BasisMat F m p,
      ∀ i, equations H Y i = (extended S Y).coeff i.val := by
  obtain ⟨a, ha⟩ := extended_ordered S
  choose b hb using (ordered_as_form (F := F) (N := m+p) (m := m))
  refine ⟨fun i I => ∑ r, (a r).coeff i.val * b r I, fun Y i => ?_⟩
  simp only [ha, finsetSum_coeff, smul_eq_C_mul, coeff_C_mul, hb, equations, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun I _ => ?_
  ring

theorem extended_good {S : Plant m p} (hs : S ∈ good m p) {Y : BasisMat ℝ m p}
    (hy : Frame Y) : extended S Y ≠ 0 := by
  intro h
  apply hs
  refine ⟨_, hy.map Complex.ofRealHom, ?_⟩
  rw [show complexPlant S = plantMap S Complex.ofRealHom from rfl, extended_map, h, Polynomial.map_zero]

theorem exact_of_good {S : Plant m p} (hs : S ∈ good m p) {Y : BasisMat ℝ m p}
    (hy : Frame Y) {T : RPoly} (he : extended S Y = C (upper Y).det * T) :
    (upper Y).det ≠ 0 ∧ (closedLoop S (lower Y * (upper Y)⁻¹)).charpoly = T := by
  have hu : (upper Y).det ≠ 0 := by
    intro h
    exact extended_good hs hy (by rw [he, h, C_0, zero_mul])
  refine ⟨hu, mul_left_cancel₀ (C_ne_zero.mpr hu) ?_⟩
  exact (extended_affine S Y hu).symm.trans he

theorem target_equations (S : Plant m p) (T : RPoly) (hm : T.Monic) (hd : T.natDegree = m*p) :
    ∃ H : Forms ℝ m (m+p) (m*p), ∀ Y : BasisMat ℝ m p,
      (∀ i, equations H Y i = (extended S Y).coeff i.val - (upper Y).det * T.coeff i.val) ∧
      (equations H Y = 0 ↔ extended S Y = C (upper Y).det * T) := by
  obtain ⟨E, he⟩ := forms_of_extended S
  let H : Forms ℝ m (m+p) (m*p) :=
    fun i I => E i.castSucc I - E (Fin.last _) I * T.coeff i.val
  refine ⟨H, fun Y => ?_⟩
  have h (i : Fin (m*p)) : equations H Y i =
      (extended S Y).coeff i.val - (upper Y).det * T.coeff i.val := by
    calc
      _ = equations E Y i.castSucc - equations E Y (Fin.last _) * T.coeff i.val := by
        simp only [H, equations, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro I _
        ring
      _ = _ := by rw [he, he, Fin.val_last, (extended_degree S Y).2]; rfl
  refine ⟨h, ?_⟩
  constructor
  · intro hh
    apply (ext_iff_natDegree_le (extended_degree S Y).1 ((natDegree_C_mul_le _ _).trans hd.le)).mpr
    intro i hi
    rw [coeff_C_mul]
    rcases hi.eq_or_lt with rfl | hi
    · rw [(extended_degree S Y).2, ← hd, hm.coeff_natDegree, mul_one]
    · exact sub_eq_zero.mp ((h ⟨i, hi⟩).symm.trans (congrFun hh _))
  · intro hh
    ext i
    rw [h, hh, coeff_C_mul, sub_self, Pi.zero_apply]

theorem targetForms : TargetForms := by
  intro m p _ _
  refine ⟨fun _ _ => forms_of_extended, ?_⟩
  intro S T hm hd
  obtain ⟨H, he⟩ := target_equations S T hm hd
  refine ⟨H, fun Y hy => ⟨(he Y).1, ?_, fun hs h => exact_of_good hs hy ((he Y).2.mp h)⟩⟩
  rw [(he Y).2]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨c, hc⟩
  have ht := (extended_degree S Y).2
  rw [hc, coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one] at ht
  rwa [← ht]

end Degree
end CriticalFeedback
