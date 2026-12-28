module

public import Solution.Wronskian

/-!
# A real plant with no complex base point

We apply polynomial row reduction over the reals. The transformations
remain invertible over the complex numbers. The chosen real companion
plant complexifies to exactly the companion of the complex polynomial
matrix, so its determinant identity holds for every complex frame.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback

variable {m p N : ℕ} {F : Type} [Field F]

@[expose] def selection (F : Type) [Field F] (r : Fin m → Fin N) : Mat F N m :=
  (1 : Mat F N N).submatrix id r

theorem selection_frame {r : Fin m → Fin N} (hr : Function.Injective r) :
    Frame (selection F r) := by
  apply frame_of_submatrix (r := r)
  have he : (selection F r).submatrix r id = 1 := Matrix.submatrix_one r hr
  rw [he, det_one]
  exact one_ne_zero

theorem planeDet_selection (V : Mat (Polynomial F) m N) (r : Fin m → Fin N) :
    planeDet V (selection F r) = minor V r := by
  rw [planeDet, selection, ← submatrix_map, Matrix.map_one _ C_0 C_1]
  have he := Matrix.submatrix_mul V (1 : Mat (Polynomial F) N N) id id r Function.bijective_id
  rw [submatrix_id_id, Matrix.mul_one] at he
  rw [← he]
  rfl

theorem zero_minor_of_noninjective {R : Type} [CommRing R] (V : Mat R m N)
    {r : Fin m → Fin N} (h : ¬Function.Injective r) : minor V r = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hne⟩ := h
  exact Matrix.det_zero_of_column_eq hne (fun _ => by simp [he])

theorem minor_degree_of_plane {V : Mat (Polynomial F) m N} {n : ℕ}
    (h : ∀ Y : Mat F N m, Frame Y → (planeDet V Y).natDegree ≤ n) :
    minorsLE n V := by
  intro I
  by_cases hi : Function.Injective I
  · rw [← planeDet_selection]
    exact h _ (selection_frame hi)
  · rw [zero_minor_of_noninjective _ hi, natDegree_zero]
    exact Nat.zero_le _

namespace Degree

theorem real_baseFree_of_complex {V : Mat RPoly m N} (h : BaseFree (complexRows V)) :
    BaseFree V := by
  intro Y hy he
  apply h _ (hy.map Complex.ofRealHom)
  rw [complexRows, planeDet_map, he, Polynomial.map_zero]

theorem complexRows_mul {r : ℕ} (V : Mat RPoly m N) (D : Mat RPoly N r) :
    complexRows (V * D) = complexRows V * complexRows D :=
  Matrix.map_mul (f := mapRingHom Complex.ofRealHom)

theorem complexRows_coeff (W : Mat RPoly m N) (n : ℕ) :
    coefficient (complexRows W) n = (coefficient W n).map Complex.ofReal := by
  ext i j
  exact Polynomial.coeff_map _ _

theorem complexRows_baseFree {V : Mat RPoly m N} (h : BaseFree (complexRows V))
    {U : Mat RPoly m m} (hu : Unimodular U) {D : Mat ℝ N N} (hd : D.det ≠ 0) :
    BaseFree (complexRows (U * V * D.map C)) := by
  have hu' : (complexRows U).det ≠ 0 := by
    change (U.map (mapRingHom Complex.ofRealHom)).det ≠ 0
    rw [det_map_ring]
    exact (map_ne_zero_iff _ (Polynomial.map_injective _ Complex.ofRealHom.injective)).mpr hu.det_ne
  have hd' : (D.map Complex.ofRealHom).det ≠ 0 := by
    rw [det_map_ring]
    exact (map_ne_zero_iff _ Complex.ofRealHom.injective).mpr hd
  have hc : complexRows (D.map C) = (D.map Complex.ofRealHom).map C :=
    map_constant_matrix _ _
  intro Y hy
  rw [complexRows_mul, complexRows_mul, hc, planeDet, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.det_mul, ← Matrix.map_mul]
  exact mul_ne_zero hu' (h _ (frame_mul_left hd' hy))

theorem complex_realization (W : Mat RPoly m (m+p)) :
    complexPlant (realization W) = Companion.plant (complexRows W) := by
  have hA : Companion.shift ℂ m p = (Companion.shift ℝ m p).map Complex.ofRealHom := by
    ext i j
    simp [Companion.shift, apply_ite Complex.ofRealHom]
  have hC : Companion.readout ℂ m p = (Companion.readout ℝ m p).map Complex.ofRealHom := by
    ext i j
    simp [Companion.readout, apply_ite Complex.ofRealHom]
  have hL : Companion.low p (complexRows W) = (Companion.low p W).map Complex.ofRealHom := by
    ext i j
    simp [Companion.low, complexRows]
  rw [Companion.realization_eq]
  change plantMap (Companion.plant W) Complex.ofRealHom = _
  simp only [plantMap, Companion.plant, hA, hC, hL, Matrix.map_sub _ (_root_.map_sub Complex.ofRealHom),
    Matrix.map_neg _ (_root_.map_neg Complex.ofRealHom), Matrix.map_mul, Companion.left,
    Companion.right, submatrix_map]

theorem extended_complex_realization {W : Mat RPoly m (m+p)} (h : Normalized W)
    (Y : BasisMat ℂ m p) :
    extended (complexPlant (realization W)) Y = planeDet (complexRows W) Y := by
  rw [complex_realization]
  apply Companion.companion_realization
  · exact fun i j => natDegree_map_le.trans (h.1 i j)
  · rw [complexRows_coeff, h.2, map_beside,
      Matrix.map_one _ (by simp) (by simp), Matrix.map_zero _ (by simp)]

theorem good_of_normalized {W : Mat RPoly m (m+p)} (h : Normalized W)
    (hb : BaseFree (complexRows W)) : realization W ∈ good m p := by
  rintro ⟨Y,hy,he⟩
  rw [extended_complex_realization h] at he
  exact hb Y hy he

theorem wronskianWitness : WronskianWitness := by
  intro m p hm hp V
  have h : BaseFree (complexRows V) := fun _ hy => (wronskian_base hy).1
  have hd : minorsLE (m*p) V := by
    have hb := minor_degree_of_plane (V := complexRows V) (n := m*p)
      (fun _ hy => (wronskian_base hy).2)
    intro I
    have he := hb I
    change (minor (V.map (mapRingHom Complex.ofRealHom)) I).natDegree ≤ m*p at he
    rw [minor_map] at he
    exact (natDegree_map Complex.ofRealHom (p := minor V I)).ge.trans he
  obtain ⟨U,D,hu,hD,hw⟩ := normalized_representation hm hp (real_baseFree_of_complex h) hd
  have hb := complexRows_baseFree h hu hD
  exact ⟨h,hd,U,D,hu,hD,hw,hb,good_of_normalized hw hb⟩

theorem good_exists (hm : 0 < m) (hp : 0 < p) : ∃ S : Plant m p, S ∈ good m p := by
  obtain ⟨_,_,U,D,_,_,_,_,he⟩ := wronskianWitness m p hm hp
  exact ⟨_,he⟩

end Degree
end CriticalFeedback
