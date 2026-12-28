module

public import Solution.Lattice
public import Solution.Transfer

/-!
# Rational replacement by a polynomial row basis

The right inverse of the polynomial basis supplies an explicit Bézout
identity for all ordered minors. Hence the common rational multiplier is
a polynomial. Row reduction produces a minor of degree exactly mp, so this
polynomial multiplier must be constant. All equalities of minors include
the identically zero ones.
-/

public section
noncomputable section
open Matrix Polynomial Module
open scoped QuotientGroup

namespace CriticalFeedback
variable {m p N k : ℕ}

theorem ratDet_ne_zero {R : Mat RF m N} (h : nonconstantDet R)
    {Y : Mat ℝ N m} (hy : Frame Y) : ratDet R Y ≠ 0 := by
  simpa using h Y hy 0

theorem rational_row_rank {R : Mat RF m (m+p)} (h : nonconstantDet R) : R.rank = m := by
  have ht := frame_iff_det.mpr (ratDet_ne_zero h (frame_graph (0 : Gain m p)))
  exact Nat.le_antisymm R.rank_le_height (ht.ge.trans (rank_mul_le_left _ _))

namespace Lattice

theorem image_full {V : Mat RPoly k N} {D : Mat RPoly N k} (h : V * D = 1) :
    (V.map embed).rank = k := by
  have he : V.map embed * D.map embed = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (_root_.map_zero embed) (_root_.map_one embed)]
  have ht := rank_mul_le_left (V.map embed) (D.map embed)
  rw [he, rank_one, Fintype.card_fin] at ht
  exact Nat.le_antisymm (rank_le_height _) ht

theorem rows_rank {R : Mat RF m N} (hr : R.rank = m) :
    finrank RPoly (rows R) = m := by
  have := quotient_torsion_free R
  obtain ⟨V, _, D, _, hv, hd, _⟩ := split_basis (rows R) rfl rfl
  obtain ⟨⟨P,hp⟩, ⟨Q,hq⟩⟩ := span_comparison hv
  have ha := rank_mul_le_right P R
  have hb := rank_mul_le_right Q (V.map embed)
  rw [← hp, image_full hd, hr] at ha
  rw [← hq, hr, image_full hd] at hb
  exact Nat.le_antisymm ha hb

theorem completed {R : Mat RF m (m+p)} (hr : R.rank = m) :
    ∃ (V : Mat RPoly m (m+p)) (T : Mat RPoly p (m+p)) (Q : Mat RF m m),
      Unimodular (stack V T) ∧
      (∀ v, inSaturation R v ↔ ∃ a : Fin m → RPoly, a ᵥ* V = v) ∧
      (∃ u : (Fin m → Fin (m+p)) → RPoly, (∑ I, u I * minor V I) = 1) ∧
      Q.det ≠ 0 ∧ R = Q * V.map embed := by
  have := quotient_torsion_free R
  have hm := rows_rank hr
  have hp : finrank RPoly ((Ambient (m+p)) ⧸ rows R) = p := by
    have h := (rows R).finrank_quotient_add_finrank
    rw [hm, Module.finrank_pi, Fintype.card_fin] at h
    omega
  obtain ⟨V, T, D, E, hv, hd, he, hd', he'⟩ := split_basis (rows R) hm hp
  obtain ⟨Q,hq⟩ := (span_comparison hv).2
  have hu : stack V T * beside D E = 1 := by
    rw [stack_mul, mul_beside, mul_beside, hd, he, hd', he', stack_one]
  have hut : IsUnit (stack V T).det := by
    exact IsUnit.of_mul_eq_one (beside D E).det (by rw [← Matrix.det_mul, hu, det_one])
  obtain ⟨c, hc, hce⟩ := Polynomial.isUnit_iff.mp hut
  refine ⟨V, T, Q, ⟨c, hc.ne_zero, hce.symm⟩, hv, ?_, ?_, hq⟩
  · refine ⟨fun I => ∏ i, D (I i) i, ?_⟩
    have hdet := congrArg Matrix.det hd
    rw [det_mul_expand, det_one] at hdet
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hdet
  · apply frame_iff_det.mp
    have h := rank_mul_le_left Q (V.map embed)
    rw [← hq, hr] at h
    exact Nat.le_antisymm Q.rank_le_width h

end Lattice

theorem minor_left {F : Type} [CommRing F] (Q : Mat F m m) (V : Mat F m N)
    (I : Fin m → Fin N) : minor (Q * V) I = Q.det * minor V I := by
  rw [minor, submatrix_mul _ _ id id _ Function.bijective_id, submatrix_id_id, Matrix.det_mul]
  rfl

theorem minor_map {F G : Type} [CommRing F] [CommRing G] (V : Mat F m N)
    (I : Fin m → Fin N) (f : F →+* G) : minor (V.map f) I = f (minor V I) := by
  rw [minor, submatrix_map, det_map_ring]
  rfl

theorem factor_ratDet {R : Mat RF m N} {Q : Mat RF m m} {V : Mat RPoly m N}
    (h : R = Q * V.map embed) (Y : Mat ℝ N m) :
    ratDet R Y = Q.det * embed (planeDet V Y) := by
  have he : (Y.map C).map embed = Y.map (algebraMap ℝ RF) := by
    apply Matrix.ext
    intro i j
    exact embed_C _
  rw [ratDet, h, Matrix.mul_assoc, Matrix.det_mul, planeDet, ← det_map_ring, Matrix.map_mul, he]

theorem common_polynomial {R : Mat RF m N} {Q : Mat RF m m} {V : Mat RPoly m N}
    {u : (Fin m → Fin N) → RPoly} (hu : ∑ I, u I * minor V I = 1)
    (h : R = Q * V.map embed) {d : ℕ} (hd : rationalMinors d R) :
    ∃ f : RPoly, Q.det = embed f ∧ ∀ I, (f * minor V I).natDegree ≤ d := by
  choose g hg he using hd
  have hi (I : Fin m → Fin N) : Q.det * embed (minor V I) = embed (g I) := by
    rw [← minor_map, ← minor_left, ← h, he]
  let f := ∑ I, u I * g I
  have hf : Q.det = embed f := by
    calc
      _ = Q.det * embed (∑ I, u I * minor V I) := by rw [hu, _root_.map_one, mul_one]
      _ = _ := by
        simp only [f, _root_.map_sum, _root_.map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [mul_left_comm, hi]
  refine ⟨f, hf, fun I => ?_⟩
  have ht : f * minor V I = g I := embed_injective (by rw [_root_.map_mul, ← hf, hi])
  rw [ht]
  exact hg I

theorem remove_factor {V : Mat RPoly m (m+p)} (hm : 0 < m) (hp : 0 < p)
    (hv : BaseFree V) {f : RPoly} (hf : f ≠ 0)
    (hd : ∀ I, (f * minor V I).natDegree ≤ m*p) :
    minorsLE (m*p) V ∧ f = C (f.coeff 0) := by
  have hb : minorsLE (m*p) V := by
    intro I
    by_cases h : minor V I = 0
    · simp [h]
    · have ht := hd I
      rw [natDegree_mul hf h] at ht
      omega
  obtain ⟨_, _, _, _, ⟨I,hi⟩, _⟩ := rowReduction m p hm hp V hv hb
  have hne : minor V I ≠ 0 := by
    intro h
    have := Nat.mul_pos hm hp
    rw [h, natDegree_zero] at hi
    omega
  have ht := hd I
  rw [natDegree_mul hf hne, hi] at ht
  exact ⟨hb, eq_C_of_natDegree_eq_zero (by omega)⟩

theorem saturation : Saturation := by
  intro m p hm hp R h
  obtain ⟨V, T, Q, hu, hv, ⟨u, hbez⟩, hn, he⟩ := Lattice.completed (rational_row_rank h.2)
  obtain ⟨f, hf, hd⟩ := common_polynomial hbez he h.1
  have hfn : f ≠ 0 := embed_ne_zero.mp (hf ▸ hn)
  have hb : BaseFree V := by
    intro Y hy hY
    exact ratDet_ne_zero h.2 hy (by rw [factor_ratDet he, hY, _root_.map_zero, mul_zero])
  obtain ⟨hmin, hconst⟩ := remove_factor hm hp hb hfn hd
  have hq : Q.det = algebraMap ℝ RF (f.coeff 0) :=
    hf.trans ((congrArg embed hconst).trans (embed_C _))
  have hc : f.coeff 0 ≠ 0 := by
    intro hz
    exact hn (by rw [hq, hz, _root_.map_zero])
  refine ⟨V, T, _, hu, hv, ⟨u,hbez⟩, hc, ?_, hmin, ?_⟩
  · intro I
    rw [he, minor_left, minor_map, hq]
  · intro Y hy
    by_contra! hle
    have ht := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
    apply h.2 Y hy (f.coeff 0 * (planeDet V Y).coeff 0)
    rw [factor_ratDet he, hq]
    exact (congrArg (fun x => algebraMap ℝ RF (f.coeff 0) * embed x) ht).trans
      (by rw [embed_C, _root_.map_mul])


theorem normalized_representation {V : Mat RPoly m (m+p)} (hm : 0 < m) (hp : 0 < p)
    (hv : BaseFree V) (hd : minorsLE (m*p) V) :
    ∃ (U : Mat RPoly m m) (D : Mat ℝ (m+p) (m+p)),
      Unimodular U ∧ D.det ≠ 0 ∧ Normalized (U * V * D.map C) := by
  obtain ⟨U, hu, he, hr, _⟩ := rowReduction m p hm hp V hv hd
  obtain ⟨D, hn, hD⟩ := normalize_matrix hr
  exact ⟨U, D, hu, hn, normalize_rows he hD⟩

theorem normalized_planeDet (V : Mat RPoly m N) (U : Mat RPoly m m)
    (D : Mat ℝ N N) (Y : Mat ℝ N m) :
    planeDet (U * V * D.map C) Y = U.det * planeDet V (D * Y) := by
  rw [planeDet, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.det_mul, planeDet, Matrix.map_mul]

theorem margin_of_polynomial (hm : 0 < m) (hp : 0 < p) (V : Mat RPoly m (m+p))
    (hd : minorsLE (m*p) V)
    (hn : ∀ Y : BasisMat ℝ m p, Frame Y → 0 < (planeDet V Y).natDegree) :
    Margin m p hm hp := by
  have hv : BaseFree V := by
    intro Y hy he
    have := hn Y hy
    rw [he, natDegree_zero] at this
    exact Nat.lt_irrefl _ this
  obtain ⟨U, D, hu, hD, hw⟩ := normalized_representation hm hp hv hd
  apply margin_of_extended_degree hm hp (realization (U * V * D.map C))
  intro Y hy
  rw [realize m p hm hp _ hw _ hy, normalized_planeDet]
  obtain ⟨c,hc,he⟩ := hu
  rw [he, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)]
  exact hn _ (frame_mul_left hD hy)

theorem rationalTransfer : RationalTransfer := by
  intro m p hm hp
  refine ⟨?_, margin_of_complement hm hp⟩
  intro R hr
  obtain ⟨V, _, _, _, _, _, _, _, hd, hn⟩ := saturation m p hm hp R hr
  have h := margin_of_polynomial hm hp V hd hn
  exact ⟨h, h.swap⟩

end CriticalFeedback
